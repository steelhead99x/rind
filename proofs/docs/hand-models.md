# Hand models

The hand models [the hand-model quest](/quest/m2/verified/aeneas-fn-pointers.md)
retires stay until Aeneas translates the Rust they quote: the dispatch models,
`Dispatch`, `QuicDispatch`, `DigestDispatch`, `DigestAlgorithm`,
`HmacDispatch`, `AeadDispatch`, `RsaDispatch`, `RsaOaepApi`, `RsaOaepLoad`,
`RsaGenerate`, `EcdsaDispatch`,
`P256Dispatch`, and `P384Dispatch`, on function pointers and calls through `&dyn`
([AeneasVerif/aeneas#1500](https://github.com/AeneasVerif/aeneas/issues/1500));
`DigestAlgorithm`'s `Digest` also on `'static` borrows
([#727](https://github.com/AeneasVerif/aeneas/issues/727)); `HkdfExpand` on a
slice of borrowed slices
([#1186](https://github.com/AeneasVerif/aeneas/issues/1186));
`SignatureBuffer` on a closure that returns a borrow of its argument, which no
issue reports; `X86_64`'s `AesGcmModel` and `AesNohwModel`, `Portable`'s `Compare`, and `X86_64`'s
`FunsExternal`'s Keccak and ML-KEM sampler loads and stores, and `zeroise`
on raw pointers, whose model is merged only into a side branch
([#1428](https://github.com/AeneasVerif/aeneas/pull/1428)), `ptr::eq`,
`transmute`, and zipped iterators
([#1053](https://github.com/AeneasVerif/aeneas/issues/1053)).
`X86_64`'s `AesNohwCbcModel` and the composed loop in `AesGcmModel` also
depend on [mutable chunk iteration](/UPSTREAM.md#aeneas-cannot-translate-several-kinds-of-rust).
`RsaGenerate` keeps the last iteration of the two dynamic random sources
and the primality and distance filters. Aeneas translates the candidate
construction, sorting, exponent derivation and final key checks.
The `Sealer` dispatch in `AeadDispatch` keeps `GcmSealer`'s key borrow
beside its translated `State`, whose steps take the key as an argument.
`ChaChaSealerModel` models ChaCha20-Poly1305's borrow, zipped XORs, saved
keystream and the padded copy of a piece's last blocks. `Poly1305Blocks` relates the scalar state to VG's streaming
Poly1305 update wrappers.
`X86_64/MlKem`'s
`AssemblyExternal`'s `MLKEM_REJ_UNIFORM_TABLE` and `Aarch64/MlKem`'s
`AssemblyExternal`'s `mlkem_rej_uniform_vartime` on its table, too long a
literal for Lean to elaborate; `ReuseCache` on atomics and `UnsafeCell`
(its invariant `Owns c P` requires `P c.value` whenever `c` is ready), and
the `Held` hypothesis on `Cell`, which Aeneas models as pure
([#1525](https://github.com/AeneasVerif/aeneas/issues/1525)); and
`Rind/Core.lean` (and `Rind/CoreLittleEndian.lean` for the native-endian
ones) on the other standard-library items, which Aeneas's library has no
model of. `{X86_64,Aarch64}/MlKem/AssemblyExternal` models `mlkem_keygen_interleaves`
because the translation leaves `crate::low` opaque. `X86_64/FunsExternal`
takes each `Curve::oid` from DER's own translation.

`PrivateKey` reaches each curve's `Agree` impl through function pointers
(`Algorithm`'s `generate` and `load`, and `Keyed`'s `Ops`), and `HeaderProtectionKey` each
cipher's `Mask` impl (`Algorithm`'s `new` and `Masker`'s `mask`), which Aeneas
cannot translate. `Rind/X86_64/Dispatch.lean` models the agreement dispatch
and the AES header-protection statics, and `Rind/X86_64/QuicDispatch.lean` the
rest of the header-protection dispatch, by hand, in Lean definitions beside
the Rust they model, with an agreement `Algorithm` as which static it is.
P-256's key generation draws through a `dyn
RandomSource`, which Aeneas cannot translate either, and
`Rind/X86_64/P256Dispatch.lean`, which `admin/prove` also writes for aarch64,
models it the same way, for `Rind/<Arch>/Dispatch.lean` to call. The signature API's `ecdsa::KeyPair` reaches each curve's code, and
`ecdsa::PublicKey` each ECDSA key's parser and verifier, through function
pointers, and P-256's and P-384's ECDSA key generation draws through a `dyn
RandomSource`; `Rind/X86_64/EcdsaDispatch.lean`, which `admin/prove` also
writes for aarch64, models them for P-256 with SHA-256, P-384 with SHA-384, and
P-521 with SHA-512, each with fixed-length signatures, and verification on each
curve with any of the three hashes and either encoding, over `Rind/X86_64/SignatureBuffer.lean`'s model of
`Buffer::write`, whose closure returns a borrow of its argument.

`admin/prove` fails if a hand model's quote no longer matches the source, if
the source names `Ops`, builds a `Masker`, or writes its `mask` outside the
dispatch models' quotes, if it builds a digest `Algorithm` outside
`DigestAlgorithm.lean`'s, or if `signature/ecdsa.rs` mentions `Key::` or
`EcdsaKey::`, clones a `Key`, builds a `VerifyOps`, `EcdsaOps`, or
`EcdsaPair`, or reads an `ops` outside `EcdsaDispatch.lean`'s. The modeled RSA
signature and OAEP statics are built wholly by quoted code.
