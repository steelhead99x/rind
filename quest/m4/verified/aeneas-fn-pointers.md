# [XL] Every hand model of untranslated Rust is retired

## Goal

Aeneas translates the Rust that `proofs/` models by hand today, so each hand model, its quote check in `admin/prove`, and each hypothesis that stands in for Rust the translation leaves opaque is deleted, and the theorems are proven over the translation. A model whose limitation upstream has not lifted stays, listed in `proofs/README.md` with the issue that blocks it.

## Plan

Scope (maintainer, 2026-11-09): ✅ widen this one quest to retire every hand model of untranslated Rust (rejected: one quest per Aeneas limitation; leave it to the recurring re-audit). It was "Aeneas translates function pointers", which covered half of them. Re-sized from L to XL: seven kinds of limitation where there was one, ten quote-checked models of 3,451 lines that every API theorem in `proofs/` sits on, and each retirement re-proves the theorems above the model it removes.

The models, each quoting the Rust it models, which `admin/prove`'s `check_quote` calls check against the source, by the limitation that blocks them:

- Function pointers ([AeneasVerif/aeneas#1500](https://github.com/AeneasVerif/aeneas/issues/1500), open: "Function pointers are not supported yet"), the dispatch every API reaches its algorithms through:
  - `proofs/Rind/X86_64/Dispatch.lean`: `agreement::Algorithm`'s `generate` and `load` and `Keyed`'s `Ops` (`rind/src/high/agreement.rs:20`, `:253`), and `QuicDispatch.lean`: `quic::Algorithm`'s `new` and `Masker` (`rind/src/aead/quic.rs:17`, `:100`);
  - `DigestDispatch.lean` and `DigestAlgorithm.lean`: `digest::Algorithm`'s `hash` and `start` (`rind/src/high/digest.rs:20`);
  - `HmacDispatch.lean`: `hmac::Algorithm`'s `key` and the key and tag `Ops` (`rind/src/high/hmac.rs:114`, `:430`);
  - `AeadDispatch.lean`: `aead::Algorithm`'s `expand` and `Sealer`'s `Ops` (`rind/src/aead.rs:62`, `:245`);
  - `RsaDispatch.lean`: `rsa::VerificationAlgorithm`'s `verify` (`rind/src/high/signature/rsa.rs:152`);
  - `proofs/Rind/X86_64/EcdsaDispatch.lean`, which `admin/prove` also writes for aarch64: `ecdsa::VerificationAlgorithm`'s `parse`, `SigningAlgorithm`'s code, and the ECDSA statics (`rind/src/high/signature/ecdsa.rs:301`, `:497`, `:733`).
- Calls through `&dyn` (the same issue, whose title is that case): `proofs/Rind/Aarch64/P256Dispatch.lean` and `EcdsaDispatch.lean` model key generation's draws through `&mut dyn RandomSource` (`rind/src/mid/p256.rs:153`, `:223`).
- `'static` borrows ([AeneasVerif/aeneas#727](https://github.com/AeneasVerif/aeneas/issues/727), open): `DigestAlgorithm.lean` models `Digest`, whose `&'static Algorithm` (`rind/src/high/digest.rs:387`) Aeneas cannot end a borrow of `Digest` across.
- Nested borrows ([AeneasVerif/aeneas#1186](https://github.com/AeneasVerif/aeneas/issues/1186), open, a slice of slice references read in a loop): `proofs/Rind/X86_64/HkdfExpand.lean`: `Prk::expand_into`'s `info: &[&[u8]]` (`rind/src/high/hkdf.rs:76`).
- A derived `PartialEq` on an enum of borrowing variants (no issue found): `proofs/Rind/Der/FunsExternal.lean` models `asn1::Any`'s (`rind/src/high/asn1.rs:171`), through which `pkcs8::Key::decode` and `spki::decode` compare a key's algorithm parameters.
- A closure that returns a borrow of its argument (no issue found): `SignatureBuffer.lean` takes `Buffer::write`'s `write` (`rind/src/high/signature.rs:94`) as a Lean function, for `EcdsaDispatch.lean` and `RsaDispatch.lean`.
- Raw-pointer loads and stores, `transmute` constants, `as_chunks`, and zipped iterators: `proofs/Rind/X86_64/AesGcmModel.lean` models the PCLMULQDQ GHASH (`rind/src/low/x86_64/ghash.rs`) and by-8 AES-GCM (`rind/src/low/x86_64/aes_gcm.rs`), and `proofs/Rind/Portable/Compare.lean` the portable backend's constant-time compares, which read through raw pointers and `black_box` (`rind/src/low/portable/cpu.rs:33`, `:50`). `proofs/Rind/X86_64/FunsExternal.lean` models the eight-way Keccak-f's `set_row` (`rind/src/low/x86_64/sha3_keccak8_f1600.rs:307`) and the eight-way ML-KEM sampler's `load`, `store`, and `store_low` (`rind/src/low/x86_64/mlkem_sample_poly_ntt_8x.rs:200`, `:208`, `:222`). Aeneas's raw-pointer model is merged only into a side branch ([AeneasVerif/aeneas#1428](https://github.com/AeneasVerif/aeneas/pull/1428)), `Iterator::zip` has [#1053](https://github.com/AeneasVerif/aeneas/issues/1053), and no issue covers `transmute`. For AES-GCM, the next step needing no upstream change is restructuring its Rust the way the AES-NI key expansion and block cipher were, kept only if by-8 and the GHASH measure as fast as before.
- Atomics and interior mutability (no request for support found; [AeneasVerif/aeneas#1525](https://github.com/AeneasVerif/aeneas/issues/1525), open, reports `Cell::set` and `Atomic*::fetch_add` modelled as pure):
  - the `Cached` hypothesis (`P256Ecdsa.lean:1446`): `ReuseCache`'s `AtomicU8` and `UnsafeCell` (`rind/src/low/generic/reuse_cache.rs:19`);
  - the `Held` hypothesis (`P256Ecdsa.lean:1435`) and the `new_secret` half of each `Runs` hypothesis: the entry guard's thread-local `Cell` (`rind/src/low/entry.rs:8`).
- Iterator adapters Aeneas's library has no model of: `proofs/Rind/SumPasses.lean` models `sum_passes` (`rind/src/mid/mod.rs:105`), the pass loop of every public multi-scalar sum, whose `map`, `peekable`, `size_hint`, `by_ref`, and `take` it calls on a generic iterator.
- The standard library's sort: `proofs/Rind/FrostSort.lean` models FROST's `sorted` (`rind/src/high/frost.rs:1440`).
- Opaque by `admin/prove`'s choice, not a limitation: the `Drbg` hypothesis (`proofs/Rind/X86_64/P256Ecdsa.lean:1995`), which the ECDSA theorems take that `HmacDrbg` seeds and draws without panicking. Its key and value are now `hmac_drbg::State`, whose instantiation and update translate and are proven for ECVRF P-256's nonce; the step left is to translate `HmacDrbg::new` and its `RandomSource::fill` over `State` (`rind/src/high/hmac_drbg.rs`), prove them, and delete the hypothesis.
- Standard-library items Aeneas's library has no model of: `proofs/Rind/Core.lean`'s `core` and `alloc` items, modelled after the standard library. These retire as Aeneas's library gains each.

Not this quest's, and they stay:

- `proofs/Rind/X86_64/Simd.lean`: `core::arch` intrinsics are LLVM builtins with no Rust to translate. `admin/prove` tests its models against the CPU instead.
- `Fills` (`P256Ecdsa.lean:2124`), that the system random source returns, and the dispatch half of `Runs`, `RunsSha512`, `RunsValeAesGcm`, `RunsHmac`, and `RunsDigest`, which CPU the code is on: facts about the machine, not Rust.
- `ShaBlocks`, retired by its own quest.

Route:

- For the rest, retire each model once Aeneas translates its Rust; rind asks Aeneas and Charon for no features it needs, as AGENTS.md says (maintainer, 2026-12-04, [#1516](https://github.com/kixel-ai/rind/pull/1516)). Decided 2026-12-03 (maintainer, `/quest-run`, [#1516](https://github.com/kixel-ai/rind/pull/1516)): ✅ the hand models are rind's fork, so rind is never blocked on upstream and this quest only tracks the Aeneas issues under Waiting to know when each model can retire (rejected: vendoring an Aeneas fork; exempting proof tools from AGENTS.md's fork rule).
- Where a model's limitation stays, report the options, such as restructuring rind's dispatch into something Aeneas translates without losing speed, and let the maintainer pick. The AES-NI key expansion and block cipher retired that way rather than waiting on Aeneas's raw-pointer model, which is merged only into a side branch ([AeneasVerif/aeneas#1428](https://github.com/AeneasVerif/aeneas/pull/1428)): they load through `u128::from_le_bytes` and fill a local array over indexed loops, and their key setup measured as fast as before.
- Retire each model as its limitation lifts: move the Aeneas pin, translate the Rust, re-prove the theorems over it, delete the model and its `check_quote` and `only_quoted` lines, and update `proofs/README.md`'s trust base and `benchmarks/verified.toml`'s entries, which name the hand models.

## Waiting

- AeneasVerif/aeneas: function pointers and `&dyn` calls translate. Check `gh issue view 1500 --repo AeneasVerif/aeneas`; open on 2026-11-09.
- AeneasVerif/aeneas: a borrow can end across a `'static` reference. Check `gh issue view 727 --repo AeneasVerif/aeneas`; open on 2026-11-09.
- AeneasVerif/aeneas: a slice of borrowed slices translates. Check `gh issue view 1186 --repo AeneasVerif/aeneas`; open on 2026-11-09.
