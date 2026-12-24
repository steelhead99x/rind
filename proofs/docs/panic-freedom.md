### Panic freedom

`Rind/PanicFree.lean` defines `PanicFree m`, that `m` ends in no Aeneas
failure, `∀ e, m ≠ .fail e`: Aeneas translates every Rust panic, an
`unwrap`, an out-of-bounds index, an overflow, a division by zero, as one,
so `PanicFree` allows only a return (`Ok` or `Err`) or a divergence.
`PanicFree.of_spec` and `PanicFree.of_dspec` derive it from a total or
partial correctness theorem, so each entry point below takes it from the
theorem this section states for it, under that theorem's hypotheses: the
outside facts (`Runs`, `Held`, a CPU check's return), the hand models of
untranslated dispatch, the invariant its key type's constructors establish,
and for a message hashed in one call `maxInput`, past which `mid::sha2`
panics by design. A verifier reachable only through its key's constructor is
stated within that constructor's post, for every key it returns.

- every target: the DER readers in `Rind/Der/PanicFree.lean`, SEC 1,
  PKCS#8, SPKI, PKCS#1's public and private keys, and DER ECDSA signatures;
- x86_64, aarch64 and armv7 share `EcdsaPanicFree.lean` for P-256,
  P-384 and P-521. It covers agreement keys from scalars, PKCS#8 and
  SEC 1 and agreement with any peer encoding. Direct ECDSA key-pair
  loading from a scalar and public key, PKCS#8 or SEC 1 covers
  `P256_SHA256_FIXED`, `P384_SHA384_FIXED` and `P521_SHA512_FIXED`.
  ECDSA verification under a key returned by `PublicKey::new` covers
  fixed and DER signatures with SHA-256, SHA-384 or SHA-512 on every
  curve. The armv7 P-384 agreement uses the scalar
  bound established by key loading. Its SHA-2 messages also fit a
  32-bit slice, as do the other armv7 curves' and RSA's;
- x86_64, armv7 and portable cover RSA public keys from PKCS#1, SPKI and
  components, PKCS#1 v1.5 and PSS verification with SHA-256, SHA-384 or
  SHA-512, PSS with any salt length and each `verify::legacy` algorithm.
  The verification theorems take a loaded key. On x86_64 and portable,
  the SHA-256 theorems also start at the PKCS#1 and SPKI parsers;
- x86_64, aarch64, portable and MCU cover AES-KW and KWP unwrapping in
  `Rind/X86_64/AesKw.lean`, which `admin/prove` copies to the others;
- x86_64, in `Rind/X86_64/PanicFree.lean` and its imports, also covers
  Ed25519 public keys and verification under them on every CPU tier,
  X25519 agreement, RSA key pairs from PKCS#8 and PKCS#1, AES-GCM, GCM
  (including its custom-IV separate-tag open), ChaCha20-Poly1305, and
  XChaCha20-Poly1305 opening; ML-KEM
  ciphertexts, encapsulation and decapsulation keys, and decapsulation;
  X-Wing ciphertexts, encapsulation keys, and decapsulation, over
  `XWingModel`'s abstract ML-KEM-768, whose `from_bytes` and decapsulation
  returning are hypotheses until
  `quest/m4/aeneas-fn-pointers.md` lands; ML-DSA public
  keys, alone and from SPKI, one-shot verification, streaming verification
  with no limit on the combined length of the chunks, expanded secret keys
  and PKCS#8 key pairs; and SLH-DSA verification;
  `Rind/X86_64/XWingApi.lean` adds X-Wing's seed import, encapsulation keys,
  and decapsulation over the concrete ML-KEM-768 on every CPU tier;
- aarch64: `admin/prove` writes x86_64's file without its RSA and AVX-512
  IFMA sections, and its copy of `XWingApi.lean` gives X-Wing's with and
  without SHA-3. `Rind/Aarch64/Rsa.lean` covers RSA public keys from PKCS#1,
  SPKI and components and private keys from PKCS#1, PKCS#8 and components.
  It covers verification with every signature algorithm and any signature,
  SHA-2 signing under the key, hash and message bounds above, and RSA-OAEP
  loading, encryption and decryption;
- the portable backend also covers SLH-DSA verification in
  `Rind/Portable/PanicFree.lean`.
  `Rind/Portable/MlKem.lean` covers ML-KEM
  ciphertexts, encapsulation and decapsulation keys, and decapsulation
  without CPU assumptions. Its copy of `XWingApi.lean` covers seed import,
  encapsulation key parsing and decapsulation over portable ML-KEM-768.
  `Rind/Portable/GcmPanicFree.lean`, which `admin/prove` copies to
  `Rind/Mcu/`, covers AES-GCM and GCM opening on 64-bit and 32-bit targets;
- armv7, in `Rind/Armv7/PanicFree.lean`: X25519 agreement, Ed25519 public
  keys and verification, SLH-DSA verification of a message under 2^32 bytes,
  and AES-GCM, GCM, ChaCha20-Poly1305, and XChaCha20-Poly1305 opening. Its RSA corollaries are in `Rind/Armv7/Rsa.lean`
  and the shared `RsaDispatch.lean`;
- ESP32-S3, in `Rind/Mcu/PanicFree.lean`, covers ChaCha20-Poly1305 and
  XChaCha20-Poly1305 opening with the split 26-bit Poly1305 implementation.

The following proofs also cover the outer key encodings and dispatch.

- `Ed25519Keys.lean` covers SPKI and PKCS#8 on x86_64 (including IFMA),
  aarch64, armv7, both portable limb widths and ESP32-S3. On the last
  three, `Ed25519.lean` also covers public key parsing and verification.
  `X25519Agreement.lean` covers scalar and PKCS#8 loading on all but ESP32-S3.
  Portable also covers X25519 agreement and X-Wing ciphertext parsing.
- On x86_64 and aarch64, `RsaOaepLoad.lean` covers all five RSA-OAEP
  loaders, encryption and decryption. The operations inherit the hypotheses
  of `RsaOaepApi.lean` above. The message and ciphertext are arbitrary.
- `SlhDsaKeys.lean` covers raw public keys, SPKI and PKCS#8 on x86_64,
  aarch64, armv7 and 64-bit portable.
  `EcdsaPublicKey.lean` and `EcdsaPanicFree.lean` cover ECDSA SPKI for
  every curve and digest pairing on x86_64, aarch64 and armv7.
  `HpkeSetup.lean` covers agreement SPKI on x86_64 and aarch64.
  Both wrappers model the descriptor projection and call the translated
  SPKI reader. The ledger lists the files with their Rust quotes,
  `EcdsaDispatch.lean` and `Setup/FunsExternal.lean`, respectively.
- On x86_64, `AnyKey.lean` models `rind::KeyPair::from_pkcs8` through
  the selected loader. It discards
  returned values after each loader and preserves failure and divergence.
  The ECDSA signing statics use the same point parsers for ASN.1 and fixed
  signatures. The typed post-quantum table allows any selection of the
  ML-DSA and SLH-DSA parameter sets. The dispatcher and static projections
  are quote-checked until Aeneas translates function pointers.
- `HpkePanicFree.lean` on x86_64 and aarch64 covers HPKE public and
  private key parsing for the DH, ML-KEM and X-Wing table entries.
  `RecipientSafe` covers decapsulation of arbitrary wire bytes and
  both recipient and exporter setup under the key invariant. It derives
  success, rejection or divergence from the concrete decapsulator.
  The key schedule takes its existing hash bound of 2^56 bytes on
  `info`. Recipient opening takes the selected cipher's contract.


Kani's harnesses (`#[kani::proof]` in `kani_harness.rs` beside the ASN.1
reader, PKCS#1, RSA, ECDSA's DER signatures, and `high`'s selected key
documents and loaders, run by `sh/kani.sh`) are a supplemental bounded check,
not part of these proofs. They cover selected entry points and shared parsing
helpers, with inputs only up to each comment's bound, on the portable backend's
MIR. They reach some loaders before curve or RSA arithmetic, while a harness
never stands in for a `PanicFree` theorem, which every entry point still needs,
unbounded.
