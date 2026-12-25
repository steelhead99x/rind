## Layout

- [Foundations/Isa/](../Foundations/Isa/README.md) holds the unaudited x86_64
  leakage observer and the Linux x86_64 encoding check.
- [Rind/X86_64/Kraken/](../Rind/X86_64/Kraken/) holds the refinement proofs,
  including SIMD steps, RIP-relative static loads and the routines bound to
  their linked text.
- `Rind/Drop/`: [release drop glue proven on sail-arm and Kraken](release-rust.md#drops-proven-on-audited-isas):
  `Explore.lean` follows a symbolic machine down every path, `Heap.lean` has the
  allocator and what a path may do to a value's blocks, which `Blocks.lean` lists
  and `Tagged.lean` by the value's tags,
  `Aarch64.lean` and `X86_64.lean` are the two machines (`{Aarch64,X86_64}Ops.lean`
  step Sail's and Kraken's instructions, `X86_64Zero.lean` proves both wipes on
  Kraken), `{Aarch64,X86_64}Listing.lean` are the release code, which
  `just prove drop-listings` writes, `{Aarch64,X86_64}Entries.lean` each entry and
  what its value is, `{Aarch64,X86_64}Code.lean` have each entry's
  theorem, `{Aarch64,X86_64}Tagged.lean` those of an HPKE private key and a
  `rind::KeyPair`, and `{Heap,Aarch64,X86_64}Witness.lean` meet their premises.
  `DropCheck.lean` compares the code and its jump tables with the release ELF, and
  `DropPaths.lean` finds the certificates of new code.
- `hol-light/<arch>/`: rind's HOL Light proofs, one file per routine, on
  rind's fork of s2n-bignum in `thirdparty/s2n-bignum`. Shared specs and
  tactics that supplement the fork's `common/` live in `hol-light/common/`.
- `verified-garbage/VerifiedGarbage/` holds VG's ISA models, specs, implementations
  and proofs. `verified-garbage/VgOwned/` holds rind's registrations and
  shared proofs, with the axiom pins in `Rind/VgAudit/`.
  See also `verified-garbage/RindIsa/`, rind's extension of them and its programs,
  with `rind-asm`; and `verified-garbage/Cosim/`, the cosimulation of both,
  which [verified-garbage's models](vg.md#verified-garbages-models) describes.
- `curve25519-dalek/`: BAIF's translation, specs and proofs, which
  [curve25519-dalek's proofs](curve25519-dalek.md#curve25519-daleks-proofs) describes.
- `Rind/<Arch>/{Types,Funs}.lean`: Aeneas's translation, which `admin/prove`
  writes and git ignores, and `Rind/<Arch>/<Family>/{Types,Funs}.lean`, the
  families it translates on their own (`Kdf`, `MlKem`, `MlDsa`, `SlhDsa`,
  `Rsa`, `Aes`, `ChaCha20`, `Symmetric` above both cipher families,
  `Curve25519`, `Nist`, and `Curves` above both curve families), so an
  edit to one rebuilds only the proofs importing it. On x86_64 `AesOps`
  supplies AES block operations, CTR and software GHASH
  to the GCM model that the AES translation itself imports.
  The shared System V ABI imports the six raw vpaes calls from
  `VpaesModel` and the raw VAES-CBC and SSSE3 GHASH calls from
  `Aes.AssemblyExternal`. Importing the loop models here would make
  curve and ChaCha20 proofs rebuild on AES function edits.
- `Rind/<Arch>/{Types,Funs}External.lean` and `Rind/Core.lean`: what the
  translation leaves opaque and the models of standard-library items Aeneas's
  library lacks.
- `Rind/Der/`: the translation of DER signatures' and key containers'
  decoding, which every target's links, what it leaves opaque, and its
  proofs, `EcdsaSig.lean`, `Oid.lean`, and `Keys.lean`.
- `Rind/ReuseCache/`: the translation of the lock-free cache keys keep a
  value in, which every target's families call, and in `TypesExternal.lean`
  the contract its proofs, `Rind/ReuseCache.lean`, take for its atomics and
  cell. Both are private to the modules that define a key's cache invariant,
  as `Rind/ReuseCacheTest.lean` checks.
- `Rind/Argon2/`: the shared x86_64 and aarch64 translation in the generated
  `{Types,Funs}.lean`, the models of the memory wrapper, kernel, CPU guards,
  allocator and standard library in `{Types,Funs}External.lean`, and the
  scalar destination dispatch in `Block.lean`. `Wipe.lean` models the scratch
  wipe. `Backend.lean` ties the API to the target implementations in
  `Rind/<Arch>/Argon2.lean`. The trusted specifications
  are `Spec.lean` for the reference area, `MixingSpec.lean` and `BlockSpec.lean`
  for compression, `HashSpec.lean` and `HaclBlake2.lean`, HACL\*'s BLAKE2b, for
  the hashes, and `TraversalSpec.lean` for the matrix and tag. `Axioms.lean`
  checks the proofs' axiom dependencies.
- `Rind/Argon2Avx2/` proves the register rounds against the scalar
  permutation. `Rind/X86_64/Argon2Avx2*.lean` proves the complete program,
  its leakage contract and its SysV frame. `Argon2Avx2/Axioms.lean`
  checks the dependencies through dispatch.
- `Rind/Argon2Avx512/`: the register rounds and block layout, with axiom
  checks for the complete `Rind/X86_64/Argon2Avx512*.lean` program.
- `Rind/Argon2Ssse3/`: the register round and block layout, with axiom
  checks for the complete `Rind/X86_64/Argon2Ssse3*.lean` program.
- `Rind/Argon2Neon/`: the extracted constructor, CPU feature token
  and axiom checks for the `Rind/Aarch64/Argon2*.lean` assembly proofs.
- `Rind/<Arch>/S2nBignum.lean` and its family modules (`S2nCurve25519`,
  `S2nNist`, `S2nRsa`, `S2nSha3`, ...), `Rind/<Arch>/AwsLc.lean`, and
  `Rind/X86_64/ValeAesGcm.lean`: s2n-bignum's, aws-lc-verification's, and
  Vale's theorems, restated as axioms about the routines' Rust wrappers.
  The AWS and Vale docstrings quote [pinned upstream excerpts](../upstream-statements/README.md).
- `Rind/X86_64/Simd.lean`: models of the x86_64 intrinsics rind's AES,
  AES-GCM setup, partial blocks, and by-8 and by-16 kernels call;
  `Rind/X86_64/AesGcmModel.lean`: a hand model, over those intrinsics, of its
  by-8 AES-GCM and AVX-512 by-16 AES-GCM, whose raw
  pointers, `transmute` constants, `as_chunks`, and zipped iterators Aeneas
  cannot translate; `Rind/X86_64/GhashModel.lean`: the same of the AVX-512
  GHASH loop, below which Aeneas translates `Ghash` and its tables. Aeneas
  also translates `HwKey::round_keys`. The round proofs use `readKeys_eq` to expose the
  translated slice as a list for all three key sizes.
  Its composed GCM loop groups up to 24 whole 128-byte
  chunks and calls the translated CTR driver, including on the remainder.
  `Rind/X86_64/Avx512Vectors.lean`, the vectors
  `admin/avx512-vectors.rs` tests the AVX-512, VAES, and VPCLMULQDQ models
  with; `Rind/X86_64/Lanes512.lean`, those intrinsics lane by lane;
  `Rind/CallDesc.lean`, the trusted account of what Rust passes to assembly,
  with `Rind/X86_64/SysV.lean` and `Rind/Aarch64/Aapcs64.lean`, the trusted rules
  each target adds, and `Rind/Aarch64/VgCallLayout.lean`, the trusted rule for VG's
  aarch64 routines; `Rind/CallLayout.lean`, the size facts a description needs;
  `Rind/CallDescProof.lean`, `Rind/X86_64/SysVProof.lean`, and
  `Rind/Aarch64/Aapcs64Proof.lean`, which prove that every call they describe can
  happen, the last with `Rind/Aarch64/SailWitness.lean`'s loaded machine;
  `Rind/Lanes.lean`, both targets'
  vector lanes and bytes, and
  `Rind/RowSelect.lean`, what both targets' select proofs share.
- `Rind/Spec.lean` and `Rind/Bytes.lean`: the elliptic-curve, ChaCha20,
  Poly1305, and ChaCha20-Poly1305 specs and byte-conversion lemmas, and
  `Rind/ChaCha20Poly1305Test.lean`, the AEAD specs' known-answer tests; `Rind/Sha2.lean` and
  `Rind/Sha2Lemmas.lean`: SHA-512's, and `Rind/Sha2Test.lean`, its
  known-answer tests; `Rind/Exec/S2nSha512.lean`, s2n-bignum's SHA-512 spec,
  transliterated, with its equivalence proof in `Rind/S2nSha512.lean`;
  `Rind/Ed25519.lean`: Ed25519's affine group and API policy, and `Rind/HaclEd25519.lean`: HACL* `Spec.Ed25519.fst` at commit `f557259007db9933442dde10aa995c1b00bd3446`;
  `Rind/HaclP256.lean`: HACL*'s `Spec.P256.fst` at the same commit, ECDSA, ECDH and SEC 1 points, and `Rind/X86_64/P256Hacl.lean`: the P-256 theorems' encodings and ECDH, proven equal to it;
  `Rind/AfpSec1.lean`: the Archive of Formal Proofs' SEC 1, for P-384 and P-521, and `Rind/X86_64/NistAfp.lean`: those curves' encodings and ECDH, proven equal to it;
  `Rind/HaclHashSpec.lean`: HACL*'s SHA-1, SHA-256 and MD5 padding, blocking and output, and its SHA-1 and MD5 updates, proven equal to `Exec.HashSpec` at the pinned commit; `Rind/Exec/HashSpec.lean`: HMAC's, HKDF's, and PBKDF2's, and
  `Rind/HashSpecTest.lean`, their known-answer tests; `Rind/HpkeSpec.lean`: RFC
  9180's labeled key schedule, and `Rind/HpkeSpecTest.lean`, its known-answer
  tests; `Rind/Vale.lean`,
  `Rind/ValeBytes.lean`, and `Rind/Gf128.lean`: Vale's AES and GF(2^128) specs
  and their lemmas, and `Rind/AesInverse.lean`, FIPS 197's equivalent inverse
  cipher.
- `Rind/SpecTest/`: the spec tests' executable twins proven equal to their
  specs, the executable Ed25519 group operations in `Upstream.lean`, and
  `Server.lean`, the executable `admin/spec-tests` drives. See
  [the spec tests](spec-tests.md#the-spec-tests).
- `Rind/X86_64/{Dispatch,QuicDispatch,DigestDispatch,DigestAlgorithm,AeadDispatch,HmacDispatch,GcmKey}.lean`:
  the hand models of the agreement, header-protection, digest, AEAD, and HMAC
  APIs' dispatch, and of `aead::gcm::Key` over the AEAD model;
  `Rind/X86_64/Buffer.lean`: the signature modules' `Buffer` holds the bytes
  it is built from;
  `Rind/X86_64/Kdf/{TypesExternal,FunsExternal}.lean`, of what the HKDF and
  PBKDF2 pass leaves opaque, and `Rind/Aarch64/Kdf/VgExternal.lean`, of what
  aarch64's alone does; `Rind/<Arch>/MlKem/{TypesExternal,FunsExternal}.lean`,
  of what the ML-KEM pass leaves opaque, including portable's drop-time wipes,
  and `Rind/<Arch>/MlKem/AssemblyExternal.lean`, the assembly targets' opaque
  polynomial routines and their modelled wrappers.
- `Rind/Armv7/Curve25519.lean`: armv7's X25519 dispatch, with
  `ladder_neon_spec`, proven from the generated axiom for `armv7/x25519_neon.ml`'s theorem,
  over `Rind/Armv7/Dalek.lean`, the step rules proved from BAIF's theorems, and
  `Rind/Dalek.lean`, BAIF's X25519 and byte encodings as those proofs read
  them; `Rind/Armv7/Ed25519.lean`, armv7's Ed25519, over the same step rules and
  `Rind/DalekEdwards.lean`, BAIF's Edwards points and encodings in
  `Rind/Ed25519.lean`'s terms, with `Rind/Armv7/Sha512Entry.lean`, armv7's
  `RunsSha512` and the contracts derived from the generated axioms for
  `armv7/sha512_armv4.ml`, and `Rind/Armv7/Sha512Context.lean`, which `admin/prove`
  writes from x86_64's `Rind/X86_64/Sha512Context.lean`.
- `Rind/X86_64/{X25519,Sha512,ChaCha20,Ed25519}.lean`: the X25519, SHA-512,
  ChaCha20, and Ed25519 proofs, with `Rind/X86_64/Sha512Context.lean`,
  SHA-512's context, which armv7's Ed25519 hashes through too,
  `Rind/X86_64/X25519Bytes.lean`, X25519's byte and limb conversions, `Rind/X86_64/Ed25519Ifma.lean`, Ed25519's on
  pyca/verified-garbage's IFMA routines, `Rind/X86_64/VgCurve25519.lean`, the
  axioms restating those routines' theorems, `Rind/X86_64/Ed25519AvxIfma.lean`
  and `Rind/X86_64/AvxIfmaCurve25519.lean`, the same for rind's AVX-IFMA
  re-encoding of them, and `Rind/VgCurve25519.lean`,
  VG's X25519 and byte encodings as those proofs read them, `Rind/X86_64/{Blockwise,Sha,Hmac}.lean`,
  SHA-1's, SHA-256's, and HMAC's, and
  `Rind/X86_64/{DigestApi,HmacApi,Hkdf,Pbkdf2}.lean`, the digest, HMAC, HKDF,
  and PBKDF2 APIs'; `Rind/X86_64/Hpke.lean`, HPKE's key schedule and contexts;
  `Rind/X86_64/HkdfAead.lean`, HKDF's expansion to AES-GCM
  and ChaCha20-Poly1305 keys, and `Rind/X86_64/HkdfAes.lean`, to AES
  header-protection keys; `Rind/Aes.lean`, FIPS 197's AES on bytes and its
  key schedule word by word; `Rind/<Arch>/AesKey.lean`, each target's key
  expansion and block cipher on the AES instructions;
  `Rind/X86_64/{CipherConstants,AesCipher}.lean`, the AES statics and `cipher::Aes`,
  and `Rind/X86_64/{AesQuic,ChaChaQuic}.lean`, QUIC header protection.
  `Rind/X86_64/CipherBytes.lean` holds the shared byte conversions and
  `Rind/GcmSlices.lean` the slice-to-array lemmas for GCM.
  `Rind/X86_64/VaesApi.lean` proves separate-tag seal and open on VAES.
  `Rind/AesModes.lean`, `Rind/AesModesBytes.lean`, `Rind/AesCtr32.lean`, and `Rind/AesKw.lean`,
  SP 800-38A's CTR and CBC and SP 800-38F's key wrap on bytes, and
  `Rind/<Arch>/{AesModesLow,AesModesApi,AesKw}.lean`, their proofs (armv7's are
  `Rind/Armv7/{AesModes,AesModesApi,AesCtr128}.lean`);
  `Rind/HaclAes.lean`, HACL*'s `Spec.AES` and `Spec.Agile.CTR` for AES-128 and
  AES-256, transliterated, and `Rind/HaclAesEq.lean`, which proves them Vale's
  AES and `Rind/AesModes.lean`'s 128-bit-counter `aesCtr128`;
  `Rind/CryptolAesKw.lean`, cryptol-specs' AES-256, KW and KWP, transliterated,
  and `Rind/{CryptolAesEq,CryptolAesKwEq}.lean`, which prove them Vale's AES,
  FIPS 197's inverse cipher, and `Rind/Exec/AesKw.lean`'s AES-256 key wrap;
  `hol-light/x86_64/aes_hw_spec.ml`, AES on the AES-NI instructions and CTR32's
  counter blocks, for the x86_64 routines' HOL Light proofs; and
  `Rind/GhashSpec.lean` and
  `Rind/X86_64/{Ghash,PartialBlock,AesGcmGlue,AesGcm,HashBlocksLayout,HashBlocks,KeyPowers,GhashClmul,HashBlocksBridge,GhashDispatch,AesCtrLayout,AesCtr,AesCtrBridge,AesGcmBy8,AesGcmClmul,AesGcmAead,AesGcmAny,GhashAvx512,AesGcmAvx512,AesGcmVaes}.lean`:
  the AES-GCM proof, on x86_64 alone; `Rind/Aarch64/{AesGcmBytes,GhashPmull,AesGcmShort,AesGcm,AesGcmComposed,AesGcmLong,AesGcmAead,AesGcmAny}.lean`,
  aarch64's GHASH and AES-GCM proofs with
  `Rind/Aarch64/{VpaesBinding,VpaesCallsSail,VpaesWitness,VpaesFfi,GhashDispatch}.lean`, and
  `Rind/Aarch64/{AsmRuns,GhashPmullSteps,GhashPmullLayout,GhashPmullAsm,GhashPmullSail,GhashPmullBinding}.lean`,
  its PMULL GHASH assembly's proofs, and
  `Rind/Aarch64/{AesGcmShortCt,AesGcmShortHash,AesGcmShortBytes,AesGcmShortSteps,AesGcmShortInv,AesGcmShortBlocks,AesGcmShortPartial,AesGcmShortAsm,AesGcmShortSail,AesGcmShortBinding}.lean`,
  its short AES-GCM assembly's;
  `Rind/S2nGcm.lean`, s2n-bignum's AES and GHASH specs, transliterated, and
  their proofs that they are Vale's; `Rind/S2nGcmAe.lean`, its GCM-AE,
  GCM-AD, and AES key schedules, likewise; `Rind/X86_64/GcmKey.lean`, the hand model
  of `aead::gcm::Key` and its proofs. `Rind/{GcmCounter,GcmStreamProof,GcmMethods}.lean`,
  `Rind/{X86_64,Aarch64,Armv7}/GcmBackend.lean` and `Rind/X86_64/{GcmState,GcmSealer}.lean`
  cover incremental AES-GCM. `Rind/X86_64/AesGcmApi.lean`, the shared
  AES-GCM API proofs; `Rind/X86_64/AeadVec.lean`, the AEAD
  API's `Vec` buffers; `Rind/X86_64/{ChaCha20Poly1305Core,ChaCha20Poly1305Api}.lean`, the
  ChaCha20-Poly1305 and XChaCha20-Poly1305 proof down to the one pass, both
  shared with aarch64; `Rind/X86_64/ChaCha20Poly1305.lean`, the x86_64 one
  pass above aws-lc's and pyca/verified-garbage's routines, and
  `Rind/Aarch64/ChaCha20Poly1305.lean`, aarch64's; and
  `Rind/X86_64/VgChaCha20Poly1305.lean`, the x86_64 one pass over VG's IFMA
  routines;
  `Rind/VgChaCha20Poly1305.lean`, the proof that pyca/verified-garbage's
  ChaCha20-Poly1305 spec is `Rind/Spec.lean`'s, and
  `Rind/Aarch64/VgChaCha20Poly1305.lean`, the aarch64 one pass over its SVE2
  and NEON routines, and `Rind/<Arch>/Vg*Ct.lean`, the theorems that
  state the leakage of every VG routine rind calls over
  `verified-garbage/Cosim/ProgsAArch64.lean` and
  `verified-garbage/Cosim/ProgsX86_64Roots.lean`
  (`Cosim/PrintMain.lean`'s `vg-print` prints them for `admin/vg-bytes`);
  `Rind/X86_64/VgMlKem768Scrub.lean`, the ten scrubbing theorems for ML-KEM-768;
  `Rind/VgChaCha20.lean`, the proof that
  pyca/verified-garbage's ChaCha20 spec is `Rind/Spec.lean`'s,
  `Rind/VgSha3.lean`, the proof that its SHAKE128 and SHAKE256, which its
  FIPS 204 spec hashes with, are `Rind/Sha3.lean`'s sponge,
  `Rind/VgChaCha20Glue.lean`, what both targets' `cipher::ChaCha20` proofs
  share, and `Rind/{X86_64,Aarch64}/VgChaCha20.lean`, each target's glue over
  VG's routines; `Rind/VgOutcome.lean` and `Rind/<Arch>/VgMlKem.lean`, the theorems
  deriving what VG's ML-KEM-768 routines return; `Rind/VgMlKemSpec.lean`, the
  proof that VG's FIPS 203 spec is SymCrypt's at ML-KEM-768.
- `Rind/Rsa.lean` and `Rind/RsaLemmas.lean`: RFC 8017's signing,
  verification, and RSAES-OAEP, transliterated, and its lemmas;
  `Rind/RsaCrt.lean`: the proof that the CRT private operation is `m^d mod n`;
  `Rind/Hacl/RsaPss.lean`: HACL*'s `Spec.RSAPSS`, transliterated, and
  `Rind/RsaPssHacl.lean`: the proof that RFC 8017's RSASSA-PSS equals it; `Rind/X86_64/{RsaBytes,RsaPublic,RsaKey,RsaVerify,RsaPss}.lean`:
  the RSA verification proof shared with armv7, the portable backend, and
  32-bit microcontrollers.
  Each uses its own Montgomery products from
  `Rind/{X86_64,Armv7,Portable,Mcu}/RsaMont.lean`.
  `Rind/X86_64/RsaDispatch.lean` gives the hand model of the signature API's RSA
  public keys and key pairs and its theorems. `Rind/X86_64/{RsaGather,RsaExp,RsaPrivate}.lean`:
  the private operation's proof, and `Rind/X86_64/{RsaPrivKey,RsaLoad,RsaSign}.lean`:
  private key loading's and signing's. `Rind/X86_64/RsaGenerate.lean` and
  `RsaPipeline.lean` prove generation's result, using `RsaCandidates.lean` and
  `RsaDerive.lean`. `Rind/X86_64/{RsaDer,RsaOaepLoad,RsaOaep,RsaOaepApi}.lean`
  prove OAEP key loading, encoding and decoding and the API operations over them.
- `Rind/Aarch64/RsaMont.lean`: the Montgomery product proofs derived from
  `Rind/Aarch64/RsaMontBridge.lean`; `Rind/Aarch64/Rsa.lean`: the
  signature API's RSA verification, key loading and SHA-2 signing theorems;
  `Rind/Aarch64/VgRsaAudit.lean`: its DER loaders with VG's precomputation
  supplied. `Rind/{Portable,Mcu}/Rsa.lean`: SHA-256 verification with the
  Montgomery products supplied.
  `admin/prove` generates the aarch64 OAEP proofs from the shared x86_64 files.
- `Rind/SymCrypt/{Defs,Sha3}.lean`: SymCrypt's Lean FIPS 202 spec, vendored;
  `Rind/Exec/Keccak.lean` and `Rind/Keccak.lean` hold s2n-bignum's Keccak spec and its proof
  that it is SymCrypt's; `Rind/Sha3.lean`: the sponge over bytes, and its
  proof that it is SymCrypt's; `Rind/KeccakStates.lean`: Keccak-f states as
  lanes, shared by `Rind/<Arch>/KeccakDispatch.lean`: rind's Keccak-f dispatch
  on each target, and `Rind/Portable/Keccak.lean`: the portable backend's
  Keccak-f; `Rind/X86_64/Sha3.lean`: the SHA-3 and
  SHAKE proofs, which `admin/prove` writes for aarch64, armv7, and the portable backend.
- `Rind/SlhDsa.lean`: FIPS 205's SLH-DSA, transliterated over the SHA-2,
  SHAKE256, HMAC, and MGF1 specs above, which `admin/spec-tests` runs on
  ACVP's vectors and against rind, and which the `SlhDsa*.lean` proofs state
  rind's against; `Rind/SlhDsaTree.lean`, `Rind/SlhDsaChainOrder.lean`, and
  `Rind/SlhDsaWots.lean`: their target-independent lemmas.
- `Rind/SymCrypt/{NatBit,Round,Xof,MlKem,MlKemPolynomials,MlKemNtt}.lean`:
  SymCrypt's Lean FIPS 203 spec and its NTT lemmas, vendored;
  `Rind/MlKem.lean`: FIPS 203's NTT and inverse NTT in closed form;
  `Rind/S2nMlKem.lean`: s2n-bignum's ML-KEM specs, transliterated, and their
  proofs that they are FIPS 203's; `Rind/MlKemCoding.lean`: FIPS 203's byte
  coding, compression, and CBD sampling bit by bit and coefficient by
  coefficient; `Rind/X86_64/MlKemCoding.lean`, on all three targets: that rind's
  decompression, message coding, and CBD sampling are FIPS 203's;
  `Rind/X86_64/MlKemGeneric.lean`: that Rust ciphertext compression is
  FIPS 203's on the generic path;
  `Rind/Aarch64/MlKemGeneric.lean`: that aarch64's Rust 12-bit
  unpacking is; `Rind/MlKemPacking.lean`: packed words as FIPS 203's
  `ByteEncode`; `Rind/<Arch>/MlKemRoutines.lean`: the contracts for the
  x86_64 and aarch64 ML-KEM routines and their specs in FIPS 203's terms, just
  sampling and addition on portable;
  `Rind/<Arch>/MlKemLayout.lean`: all three targets' routines under one set of
  names; and, on all three targets, `Rind/X86_64/MlKemPoly.lean`: `mid::mlkem`'s
  vector operations over them; `Rind/X86_64/MlKemCbd.lean`: rind's noise
  sampling; `Rind/X86_64/MlKemPke.lean`: ML-KEM's K-PKE decryption;
  `Rind/X86_64/MlKemEncrypt.lean`: its encryption; `Rind/MlKemSample.lean`:
  FIPS 203's `SampleNTT` as SHAKE128's first 256 candidates below `q`;
  `Rind/X86_64/MlKemTail.lean`, on all three targets: `tail_case` and the
  sampling inputs' layout; `Rind/X86_64/MlKemSample.lean`: rind's matrix
  sampling and `Decoded::new`; `Rind/X86_64/MlKemSample8x.lean`:
  ML-KEM-1024's matrix, eight polynomials at a time;
  `Rind/X86_64/MlKemKeygen.lean`: K-PKE key generation;
  `Rind/X86_64/MlKemKeygenRow.lean`: the lanes of x86_64's and aarch64's
  interleaved key generation;
  `Rind/X86_64/MlKemKem.lean`: its encapsulation, the encapsulation key
  check, and decapsulation of a key with its decoded form, as FIPS 203's;
  `Rind/X86_64/MlKemDecapKey.lean`: its decapsulation key parsing, as FIPS
  203's input checks, key generation, and decapsulation of any key, VG's
  routines included where they run; `Rind/X86_64/KemModel.lean`: the hand
  model of the parameter sets' impls;
  `Rind/X86_64/MlKemApi.lean`: the KEM API for ML-KEM-512, ML-KEM-768, and
  ML-KEM-1024.
- `Rind/XWing.lean`: draft-connolly-cfrg-xwing-kem, transliterated;
  `Rind/X86_64/XWingModel.lean`: the hand model of X-Wing's keys and
  `impl Algorithm for XWing`; `Rind/X86_64/XWing.lean`, on all three targets:
  X-Wing's construction and public KEM wrappers, given ML-KEM-768's
  contracts. `Rind/X86_64/XWingApi.lean` instantiates them on all three targets.
  `Rind/Aarch64/XWingDispatch.lean` answers its CPU checks from SHA-3's.
- `Rind/<Arch>/ShaBlocks.lean`: SHA-1 and SHA-256's block
  functions, SHA-1's padded last blocks, and SHA-256's padded last blocks and
  finish; `Rind/Aarch64/Sha256Hw.lean` and `Rind/Aarch64/Sha256x4.lean`, the
  wrapper theorems for the AArch64 routines, and
  `Rind/Aarch64/Sha256{Hw,Scalar,x4}Asm.lean`, their Lean proofs, which
  `Rind/Aarch64/Sha256Sail.lean` lifts to Arm's Sail model;
  `Rind/Aarch64/Sha1Sail.lean`, the same theorems for both AArch64 SHA-1
  routines, over their proofs in `Rind/Aarch64/Sha1{Hw,Nohw}Routine.lean` and
  their words and table in `Rind/Aarch64/Sha1Layout.lean`;
  `Rind/Aarch64/ShaCall.lean`, what the call rule gives all five proofs;
  `Rind/X86_64/Sha1Bridge.lean`, the theorem for x86_64's integer SHA-1 routine,
  over its proof in `Rind/X86_64/Sha1Proof.lean`;
  `Rind/X86_64/Sha256Shaext.lean`, the theorems for
  x86_64's routines for the SHA extensions and the proof of the finish's
  padding; and `Rind/Exec/S2nSha256.lean`, s2n-bignum's SHA-256
  spec, with its equivalence proof in `Rind/S2nSha256.lean`;
  `Rind/HolSha1.lean`, the same of rind's HOL Light SHA-1 spec,
  `sha1_spec.ml`, which armv7's SHA-1 proofs state;
  `Rind/S2nChaCha20Poly1305.lean`, rind's HOL Light ChaCha20-Poly1305 spec,
  transliterated, and its proof that it is `Rind/Spec.lean`'s.
- `admin/prove` copies the other `Rind/X86_64/` models and proofs to
  `Rind/Aarch64/` with the target renamed, and the hash, KDF,
  header-protection, SHA-3 and SHAKE, and RSA verification ones to
  `Rind/Portable/`. It copies the bitsliced AES's to `Rind/{Portable,Armv7,Mcu}/`,
  and `Rind/Portable/AesSchedule{,Witnesses}.lean`, its key types' proofs, to the last two.
  `Rind/{Portable,Mcu}/` also take `CipherConstants`, `AesCipher`, `AesModesApi`,
  `AesKw` and `KwWitnesses`,
  and `Rind/Mcu/` the portable `AesKey`, `AesModesLow` and `AesModesWitnesses` they rest on.
  For AES-GCM and AES header protection both take armv7's `AesGcm` and `GcmBackend` and
  x86_64's `GhashFold`, `AeadDispatch`, `AeadVec`, `AesGcmApi`, `GcmKey`, `GcmState`,
  `GcmSealer`, `AesQuicDispatch` and `AesQuic`; `Rind/Mcu/` also takes the portable
  `GcmPanicFree` and `GcmWitnesses`.
- `Rind/Portable/{TypesExternal,FunsExternal,Sha256Compress,Sha512Compress,Sha512Entry,ShaBlocks,CtEqual,Mont,RsaMont,Bignum}.lean`:
  the portable backend's opaque items and its own proofs, which [the portable backend](portable.md#the-portable-backend) describes.
- `admin/prove` copies the portable backend's SHA-256 block, hash, HMAC, and
  header-protection files to `Rind/Mcu/` with the namespace renamed. It
  also shares x86_64's single-block ChaCha20 proof, AEAD dispatch and
  `Vec` model. The `ChaCha20*`, `HChaCha20` and
  `Poly1305*` files cover the ESP32-S3 AEADs.
  `Rind/Mcu/{TypesExternal,FunsExternal,Sha512Rolled,Sha512Entry,ShaBlocks,HashAxioms,Axioms}.lean`:
  the microcontroller build's opaque items and its own proofs, which
  [32-bit microcontrollers](mcu.md#32-bit-microcontrollers) describes, over `Rind/Sha2Rounds.lean`'s lemmas.
- `Rind/NistGroup.lean`: that the NIST curves' `nist.add` is the addition of
  Mathlib's group of points on the curve; `Rind/NistOrder.lean`: that every
  finite point has order n, by counting the curve's points;
  `Rind/P256Group.lean`: that `p256` is prime, by a Pratt certificate;
  `Rind/N256Prime.lean`: that `n256` is prime; `Rind/P256Multiples.lean`: the
  group laws and multiples ECDSA's twin multiplication relies on;
  `Rind/P384Multiples.lean`: the same for P-384; `Rind/P521Group.lean`: that
  `p521` is prime, by Lucas–Lehmer, `n521` is prime, by a Pratt certificate,
  and G and its multiples by [1, n) are finite points of order n.
- `Rind/Edwards.lean`: the twisted Edwards group law, from the Beneficial AI
  Foundation's curve25519-dalek simulation under the MIT license;
  `Rind/Ed25519Group.lean`: that `d` is a non-square, so `edMul` and `edPow`
  are that group's addition and multiples, that `L` is prime, by a Pratt
  certificate, the group's orders, and `half_size_iff`, the half-size check's
  argument;
  `Rind/X86_64/HalfSize.lean`, on both targets: `mid::half_size::split`;
  `Rind/Ed25519Points.lean`: extended and cached coordinates with
  curve25519-dalek's doubling and addition;
- `Rind/X86_64/Naf.lean`, on both targets: that `low::generic::naf::public_naf`
  writes a scalar's width-2, width-4, width-5, width-6, or width-8 non-adjacent
  form, for any number of words, which P-256's and P-384's ECDSA verification
  and Ed25519's multi-scalar multiplication read;
  `Rind/X86_64/Ed25519Msm.lean`: that multiplication, its static tables
  included.
- `Rind/X86_64/P521Msm.lean`, on both targets: P-521's point operations over
  s2n-bignum's routines, and `Field.as_affine_spec`, that
  `JacobianPoint::as_affine` returns the reduced affine coordinates of a
  finite point and `(0, 0)` at infinity. `Rind/X86_64/P256Mont.lean` covers Montgomery
  representatives in `P256.Field` on x86_64, aarch64 and armv7.
  `Rind/X86_64/NistField.lean` covers Montgomery representatives in
  `P384.Field` and reduced values in `P521.Field` on x86_64 and aarch64.
  `Rind/X86_64/NistBytes.lean`: P-521's big-endian reads.
- `Rind/X86_64/P256Agree.lean` and `Rind/X86_64/P256.lean`: the P-256 curve
  and key generation proofs on both targets. `Rind/X86_64/P256Agreement.lean`
  applies them to the agreement API.
- `Rind/VgNist.lean`: that pyca/verified-garbage's NIST curve specs are
  rind's for any curve that matches; `Rind/VgP256.lean` and
  `Rind/VgP384.lean`: that VG's P-256 and P-384 match, and
  `Rind/<Arch>/VgP256.lean` and `Rind/<Arch>/VgP384.lean`, one per target,
  the proofs using VG's checked P-256 and P-384 contracts.
- `Rind/P256Booth.lean`: the arithmetic of x86_64's Booth-recoded generator
  multiplication.
- `Rind/<Arch>/P256Table.lean` and `Rind/<Arch>/P256Base.lean`, one per
  target: its generator table's proof, and what the shared proofs take of its
  generator multiplication and table, `base_multiply_spec` and `first_row`,
  with x86_64's `jac_base_multiply_spec` for its key check.
- `Rind/X86_64/EcdsaDispatch.lean`, `Rind/X86_64/P256Ecdsa.lean`, and
  `Rind/X86_64/P256Signature.lean`, on both targets, over
  `Rind/<Arch>/P256KeyCheck.lean`, one per target: the hand model of ECDSA's
  dispatch and key generation, the proof of `high::ecdsa` and `mid::p256`'s
  ECDSA at P-256, the signature API's theorems, and each target's check of a
  key pair's public key.
- `Rind/X86_64/P384Ecdsa.lean` and `Rind/X86_64/P384Signature.lean`, on both
  targets, over `Rind/<Arch>/P384KeyCheck.lean`, one per target: the same for
  P-384 with a digest of any length, SHA-384 among them.
  `P384SignatureAudit.lean`, on x86_64 alone, closes signing's HMAC premise.
- `Rind/X86_64/P521Ecdsa.lean` and `Rind/X86_64/P521Signature.lean`, on both
  targets, over `Rind/<Arch>/P521KeyCheck.lean`, one per target: the same for
  P-521 with SHA-512.
- `Rind/X86_64/KeyLoad.lean`, on both targets: P-256 and P-384 PKCS#8 and
  SEC 1 key loading for signatures over `Rind/Der/Keys.lean`'s decoders.
  `P256AgreementKeyLoad.lean` and `P384AgreementKeyLoad.lean` apply the
  same decoders to the agreement API.
- `Rind/X86_64/EcdsaPublicKey.lean`, on both targets: the signature API's
  P-256, P-384, and P-521 `ecdsa::PublicKey::new` of every SEC 1 point form, over
  `sec1::hybrid` and each curve's `PublicKey::decompress`, with each curve's own
  hash and, as `public_key_new_fixed` and `public_key_new_asn1`, any other;
  `Rind/X86_64/EcdsaPanicFree.lean`, on both targets and armv7: that
  key loading, agreement, SPKI parsing and verification with any of
  the three hashes never panic under their entry-point hypotheses;
  `Rind/X86_64/P256Decompress.lean` and `Rind/X86_64/P384Decompress.lean`, on
  both targets: that `from_x962_compressed` returns the point SEC 1's
  decompression names, or an error when there is none.
