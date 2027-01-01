# [XL] Every hand model of untranslated Rust is retired

## Goal

Aeneas translates the Rust that `proofs/` models by hand today, so each hand model, its quote check in `admin/prove`, and each hypothesis that stands in for Rust the translation leaves opaque is deleted, and the theorems are proven over the translation. A model whose limitation upstream has not lifted stays, listed in `proofs/README.md` with the issue that blocks it.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit, superseding the 2026-12-06 `#1584` fn-pointer hold; amended 2026-12-25 to reconcile `#2798`/`#2805`): ✅ pull high-level dispatch models (`*Dispatch.lean`, `DigestAlgorithm`, `Setup`/`Constructors` dispatch shims) and avoidable `Rind/Core.lean` stdlib models out of `m4` into `m1` (`pub const` enum dispatch for the asymmetric modules, done in [PR #3012](https://github.com/kixel-ai/rind/pull/3012) and [PR #2973](https://github.com/kixel-ai/rind/pull/2973), monomorphic-aead, [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md), and [monomorphic-hmac-hkdf-pbkdf2](/quest/m0/monomorphic-hmac-hkdf-pbkdf2.md) for monomorphic symmetric/hash APIs, and `trim-core-hand-models`, done) so they are eliminated before release instead of waiting on `AeneasVerif/aeneas#1500` and `#727` (rejected: keeping ~6,500 LOC of hand-rolled dispatch models in `m4` for manual sign-off).

This `m4` quest now tracks ONLY the upstream-Aeneas-blocked remnants that cannot be cleanly restructured in Rust:
- `ReuseCache` atomics & `UnsafeCell` (`proofs/Rind/ReuseCache/TypesExternal.lean`) and `Entry`'s thread-local `Cell` ([AeneasVerif/aeneas#1525](https://github.com/AeneasVerif/aeneas/issues/1525));
- Raw-pointer `zeroise` (`X86_64/FunsExternal.lean`, [AeneasVerif/aeneas#1428](https://github.com/AeneasVerif/aeneas/pull/1428));
- AArch64 ML-KEM's 4096-byte rejection-table literal (`Aarch64/MlKem/AssemblyExternal.lean`);
- Unavoidable `core`/`alloc` stdlib models retained in `proofs/Rind/Core/`.

The models still owned by this `m4` quest, each quoting the Rust it models (checked against the source by `admin/prove`'s `check_quote`), by the limitation that blocks them:

- Raw-pointer loads and stores: `proofs/Rind/X86_64/FunsExternal.lean` models the wipe `zeroise` (`rind/src/low/generic/zeroise.rs:10`). Aeneas's raw-pointer model is merged only into a side branch ([AeneasVerif/aeneas#1428](https://github.com/AeneasVerif/aeneas/pull/1428)).
- Atomics and interior mutability (no request for support found; [AeneasVerif/aeneas#1525](https://github.com/AeneasVerif/aeneas/issues/1525), open, reports `Cell::set` and `Atomic*::fetch_add` modelled as pure):
  - `proofs/Rind/ReuseCache/TypesExternal.lean` states a contract, no model, for the six `ReuseCache` methods over its `AtomicU32` and `UnsafeCell`, which `admin/loom` checks of the Rust;
  - `proofs/Rind/*/Rsa/{TypesExternal,FunsExternal}.lean` model `WaitOnce`, the cell an RSA public key keeps its encoding in, as the value its constructor takes (`rind/src/low/generic/wait_once.rs`), on every target but mcu, which has none;
  - the `Held` hypothesis (`P256Ecdsa.lean:1435`) and the `new_secret` half of each `Runs` hypothesis: the entry guard's thread-local `Cell` (`rind/src/low/entry.rs:8`).
- A literal too long for Lean to elaborate: `proofs/Rind/Aarch64/MlKem/AssemblyExternal.lean` quotes aarch64's rejection sampler wrapper (`rind/src/low/aarch64/mlkem.rs:32`), which passes the 4096-byte table; x86_64 translates its wrapper and leaves only the table opaque.
- Opaque by `admin/prove`'s choice, not a limitation: `proofs/Rind/X86_64/MlKem/AssemblyExternal.lean`'s `mlkem_keygen_interleaves` (`rind/src/low/mod.rs:413`), since the translation leaves `crate::low` opaque, and `proofs/Rind/X86_64/FunsExternal.lean`'s P-256 and P-384 `Curve::oid` (`rind/src/high/curve.rs`), which it takes from DER's own translation. P-521's signing theorem takes `RunsHmac512` on x86_64, which `runsHmac512` proves with the axiom `sysv_x86_64_call.vghmac`. Discharge that premise as `p384_ecdsa_sign_closed` does for P-384.
- A parser between two translations' `asn1` types: `proofs/Rind/X86_64/HpkeSetup.lean` models `agreement::PublicKey::from_spki` over DER's own translation (`rind/src/high/agreement.rs`'s `decode_spki`). A helper in `spki` that takes the curve's OID, naming no `asn1` type, would let Aeneas translate it.
- Standard-library items Aeneas's library has no model of: the unavoidable `core` and `alloc` items retained in `proofs/Rind/Core/`, modelled after the standard library. These retire as Aeneas's library gains each.

Not this quest's, and they stay or move elsewhere:

- Symmetric/hash function-pointer dispatch models (`DigestDispatch` and `DigestAlgorithm` in [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md); `HmacDispatch` in [monomorphic-hmac-hkdf-pbkdf2](/quest/m0/monomorphic-hmac-hkdf-pbkdf2.md)): retired directly in `m1/foundations/` via monomorphic generic APIs without waiting on [AeneasVerif/aeneas#1500](https://github.com/AeneasVerif/aeneas/issues/1500) (maintainer, 2026-12-24 / 2026-12-25).
- Asymmetric function-pointer dispatch models: `agreement`, `hpke`, `rsa`, and `oaep` match on enums, which Aeneas translates ([PR #2838](https://github.com/kixel-ai/rind/pull/2838), [PR #3012](https://github.com/kixel-ai/rind/pull/3012), [PR #2973](https://github.com/kixel-ai/rind/pull/2973)), and `EcdsaDispatch`, `EcdsaPublicKey`, and `AnyKey` are retired in `m1/foundations/` by [monomorphic-ecdsa](/quest/m0/monomorphic-ecdsa.md) (maintainer, 2026-12-27).

- `proofs/Rind/X86_64/Simd.lean` and the `low/{x86_64,aarch64}` SIMD-intrinsic kernel hand-models (`AesGcmModel.lean`): retired by moving those SIMD kernels to assembly in [simd-to-asm](/quest/m1/foundations/simd-to-asm/README.md) rather than waiting on Aeneas raw-pointer or `transmute` support (maintainer, 2026-12-18).
- Removable computing hand models retired by restructuring Rust or binding proven assembly rather than waiting on upstream Aeneas (maintainer, 2026-12-22, [PR #2527](https://github.com/kixel-ai/rind/pull/2527#issuecomment-7956171276)): `Aarch64/Aes/FunsExternal.lean`'s result-restating AES block/key-setup/inversion/CTR/CBC models (bound to proven assembly) in [PR #2580](https://github.com/kixel-ai/rind/pull/2580).
- `getrandom.Returns` (`Rind/Core.lean`), that the system source returns on the zeroed buffer of the requested length, and the dispatch half of `Runs`, `RunsSha512`, `RunsValeAesGcm`, `RunsHmac`, and `RunsDigest`, which CPU the code is on: facts about the machine, not Rust.
- `ShaBlocks`, retired by its own quest.

Route:

- For the rest, retire each model once Aeneas translates its Rust; rind asks Aeneas and Charon for no features it needs, as AGENTS.md says (maintainer, 2026-12-04, [#1516](https://github.com/kixel-ai/rind/pull/1516)). Decided 2026-12-03 (maintainer, `/quest-run`, [#1516](https://github.com/kixel-ai/rind/pull/1516)): ✅ the hand models are rind's fork, so rind is never blocked on upstream and this quest only tracks the Aeneas issues under Waiting to know when each model can retire (rejected: vendoring an Aeneas fork; exempting proof tools from AGENTS.md's fork rule).
- Where a model's limitation stays, report the options, such as restructuring rind's dispatch into something Aeneas translates without losing speed, and let the maintainer pick. The AES-NI key expansion and block cipher retired that way rather than waiting on Aeneas's raw-pointer model, which is merged only into a side branch ([AeneasVerif/aeneas#1428](https://github.com/AeneasVerif/aeneas/pull/1428)): they load through `u128::from_le_bytes` and fill a local array over indexed loops, and their key setup measured as fast as before.
- `asn1::Any`'s derived `PartialEq`, which compares the slices both sides borrow through a borrow of each, retired the same way ([#1584](https://github.com/kixel-ai/rind/pull/1584)): `pkcs8::Key::decode` and `spki::decode` compare a key's algorithm parameters through `asn1::same_any`, which takes both by value and hands the found one back, and `proofs/Rind/Der/Keys.lean` proves key loading over its translation.
- Decided 2026-12-06 (maintainer, `/quest-run`, [#1584](https://github.com/kixel-ai/rind/pull/1584#issuecomment-7467164924)): ✅ keep the dispatch hand models until [AeneasVerif/aeneas#1500](https://github.com/AeneasVerif/aeneas/issues/1500) lifts, keeping the binary-size property the function pointers exist for: `digest.rs` says they are the only paths to each algorithm's code, so a binary links only the algorithms it names (rejected: piloting a `match` dispatch on `digest`, which would reach every digest's code from each call).
- Retire each model as its limitation lifts: move the Aeneas pin, translate the Rust, re-prove the theorems over it, delete the model and its `check_quote` and `only_quoted` entries (until then its rows carry footnote ⁶), and update `proofs/README.md`'s trust base and `benchmarks/verified.toml`'s entries. Moved from `m2/verified/` to `m4/` on 2026-12-22 so upstream Aeneas waits live in `m4` rather than stalling `m2/verified/` and `correctness-announcement.md` (which documents any remaining upstream-blocked `?` rows honestly).

## Waiting

- AeneasVerif/aeneas: `Cell::set` and `Atomic*::fetch_add` through `&self` are modelled as effects, not pure. Check `gh issue view 1525 --repo AeneasVerif/aeneas`; open on 2026-12-06.
- AeneasVerif/aeneas: the raw-pointer heap model ([#1428](https://github.com/AeneasVerif/aeneas/pull/1428)) reaches Aeneas's main or a release. It is merged only into `cezar/std_reorg`, whose merge into main ([#1430](https://github.com/AeneasVerif/aeneas/pull/1430)) left it out. Check `gh api 'repos/AeneasVerif/aeneas/git/trees/main?recursive=1' --jq '.tree[].path' | grep Std/Heap`; on 2026-12-06 it printed nothing, main holding only the placeholder `Std/RawPtr.lean`.

## Related

- [Monomorphic typed digest API and non-consuming fork_finish](/quest/m1/foundations/monomorphic-digest.md) - retires `DigestDispatch` and `DigestAlgorithm` directly instead of waiting on `aeneas#1500`
- [Monomorphic typed HMAC, HKDF, and PBKDF2 APIs](/quest/m0/monomorphic-hmac-hkdf-pbkdf2.md) - retires `HmacDispatch` directly instead of waiting on `aeneas#1500`
