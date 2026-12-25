# Hand models

The hand models [the hand-model quest](/quest/m4/aeneas-fn-pointers.md)
retires stay until Aeneas translates the Rust they quote: the dispatch models,
`Dispatch`, `QuicDispatch`, `DigestDispatch`, `DigestAlgorithm`,
`HmacDispatch`, `AeadDispatch`, `RsaDispatch`, `RsaOaepApi`, `RsaOaepLoad`,
and `EcdsaDispatch`, on function pointers
([AeneasVerif/aeneas#1500](https://github.com/AeneasVerif/aeneas/issues/1500));
`X86_64`'s `AesGcmModel` and `GhashModel`, and `X86_64`'s
`FunsExternal`'s `zeroise`
on raw pointers, whose model is merged only into a side branch
([#1428](https://github.com/AeneasVerif/aeneas/pull/1428)), `ptr::eq`,
`transmute`, and zipped iterators
([#1053](https://github.com/AeneasVerif/aeneas/issues/1053)).
The composed loop in `X86_64`'s `AesGcmModel` also
depends on [mutable chunk iteration](/UPSTREAM.md#aeneas-cannot-translate-several-kinds-of-rust).
The `Sealer` dispatch in `AeadDispatch` keeps `GcmSealer`'s and
`ChaCha20Poly1305Sealer`'s key borrows beside their translated `State`s, whose
steps take the key as an argument. `Poly1305Blocks` relates the scalar state to VG's streaming
Poly1305 update wrappers.
`X86_64/MlKem`'s
`AssemblyExternal`'s `MLKEM_REJ_UNIFORM_TABLE` and `Aarch64/MlKem`'s
`AssemblyExternal`'s `mlkem_rej_uniform_vartime` on its table, too long a
literal for Lean to elaborate; and the `Held` hypothesis on `Cell`, which
Aeneas models as pure
([#1525](https://github.com/AeneasVerif/aeneas/issues/1525)); and
`Rind/Core.lean` on the other standard-library items, which Aeneas's library
has no model of. `{X86_64,Aarch64}/MlKem/AssemblyExternal` models `mlkem_keygen_interleaves`
because the translation leaves `crate::low` opaque. `{X86_64,Aarch64}/ChaCha20/FunsExternal`
models `VgState::uninit` as returning bytes no proof can read, since Rust does not
say what they are. `X86_64/FunsExternal`
takes each `Curve::oid` from DER's own translation.

`PrivateKey` reaches each curve's `Agree` impl through function pointers
(`Algorithm`'s `generate` and `load`, and `Keyed`'s `Ops`), and `HeaderProtectionKey` each
cipher's `Mask` impl (`Algorithm`'s `new` and `Masker`'s `mask`), which Aeneas
cannot translate. `Rind/X86_64/Dispatch.lean` models the agreement dispatch
and the AES header-protection statics, and `Rind/X86_64/QuicDispatch.lean` the
rest of the header-protection dispatch, by hand, in Lean definitions beside
the Rust they model, with an agreement `Algorithm` as which static it is.
The signature API's `ecdsa::KeyPair` reaches each curve's code, and
`ecdsa::PublicKey` each ECDSA key's parser and verifier, through function
pointers; `Rind/X86_64/EcdsaDispatch.lean`, which `admin/prove` also
writes for aarch64, models them for P-256 with SHA-256, P-384 with SHA-384, and
P-521 with SHA-512, each with fixed-length signatures, and verification on each
curve with any of the three hashes and either encoding.

`admin/prove` fails if a hand model's quote no longer matches the source, if
the source names `Ops`, builds a `Masker`, or writes its `mask` outside the
dispatch models' quotes, if it builds a digest `Algorithm` outside
`DigestAlgorithm.lean`'s, or if `signature/ecdsa.rs` mentions `Key::` or
`EcdsaKey::`, clones a `Key`, builds a `VerifyOps`, `EcdsaOps`, or
`EcdsaPair`, or reads an `ops` outside `EcdsaDispatch.lean`'s. The modeled RSA
signature and OAEP statics are built wholly by quoted code.

## Run against the compiled Rust

A quote only shows that the Rust a model was written from has not changed.
These requests run the model and rind on the same input and compare every
result, error and written buffer. `admin/spec-tests` runs each on fixed,
boundary and random inputs, and `admin/spec-fuzz` on libFuzzer's
([spec tests](spec-tests.md)).

| Request | Hand models |
| --- | --- |
| each name in `core_models.rs` | `Rind/Core` |
| `digest-model` | `DigestAlgorithm`, `DigestDispatch` |
| `hmac-model` | `HmacDispatch` |
| `hkdf-model` | `Kdf`'s externals |
| `pbkdf2-model` | PBKDF2's `Keyed.chain` |
| `hp-model` | `QuicDispatch`, `AesQuicDispatch` |
| `argon2-model` | `Argon2/FunsExternal`'s memory |
| `aead-model`, `xchacha-model` | `AeadDispatch`, but its `Sealer` |
| `gcm-model` | `GcmKey`'s `aead::gcm::Key` |
| `rsa-model` | `RsaDispatch`'s loading and verification, its DER lifts |
| `der-model` | x86_64's `DerLink`, which the other targets' are generated from |
| `poly-words` | `Mcu/WordCast` |
| `argon-block` | the Argon2 kernels |

`digest-model` to `argon2-model` run Portable's translation and `aead-model`
to `rsa-model` MCU's. `admin/prove` generates every target's copy of those
models from x86_64's file, over that target's own kernels.

A model that proofs must not see through, such as the entry guard, is an
`opaque` with a value: compiled code runs the value and no proof can use it.

`ReuseCache`'s atomics and `UnsafeCell` have no model. Aeneas translates the
rest of it, and `Rind/ReuseCache/TypesExternal.lean` states what the proofs
assume of the type and of its six methods over those two. A use calls each of
the six at most once, so no proof can rest on two calls agreeing, which other
threads could make untrue. `cargo test -p rind-loom` checks the assumptions
against the Rust, over every interleaving of two threads. No human has signed
them yet, so `admin/lean-reviewed` leaves that file out and every theorem
resting on it stays blocked.

The contract holds for any invariant of a cache, but only if all its uses take
the same one, which it cannot say. So it is private, and each key type has one
module that names its cache's invariant and proves the cache's calls against
it. `admin/lean-modules` refuses any other module that opens the contract, and
`Rind/ReuseCacheTest.lean` checks that a theorem cannot name another
invariant.

Nothing runs these, for the reason given:

- **They call assembly, which Lean only declares**: the agreement `Dispatch`,
  `EcdsaDispatch`, RSA signing and `RsaOaepApi`/`RsaOaepLoad`, `AeadDispatch`'s
  `Sealer`, `AnyKey`, the VG wrappers (`VgAesGcm`, `VgAesCtr`, `VgRsa`,
  PBKDF2's), and
  `Rsa/AssemblyExternal`'s length guards.
- **They draw from the system's random source**, a parameter their proofs
  assume: `RandomizedNonceKey`'s seal.
- **They have no value to compare**: `VgState::uninit`.
- **They need a fault**: Argon2's refused allocation.
- **Their decoded value never leaves rind**: `privateComponentsOfDer`,
  `mlDsaOfDer`, and `DerLink`'s `pkcs8.Key.decode`, which maps its result as
  the tested `decode_curve` does.
- **[Their quest](/quest/m1/foundations/thin-rust-hand-models.md) or its splits
  replace them first**: `KemModel`, which could run since nothing under
  Portable's reaches assembly; and `XWingModel`. Assembly replaces the SIMD
  ones: `AesGcmModel` and `GhashModel`.
