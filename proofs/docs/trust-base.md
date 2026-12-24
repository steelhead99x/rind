## Trust base

Beyond Lean's kernel and the [upstream foundations](#upstream-foundations), the items below. Those that trust a Rind-authored spec
to transliterate a standard, rather than an audited upstream spec, are
unaudited until a proof shows the spec equal to an audited one, as
[`admin/lean_foundations.py`](../../admin/lean_foundations.py) records:
`admin/bench-report` marks a theorem stated in one ? at best, however many
vectors the spec passes. Whatever of `proofs/`'s own a ✓ rests on also needs the
maintainer's [signature](../../CONTRIBUTING.md#signed-foundations), which
[the ledger](../ledger/reviews.md) lists.

- Charon and Aeneas's translation, and Aeneas's models of `core`, with
  the models in `Rind/Core.lean`.
- That each hand model computes what the Rust it quotes does. They add no
  axiom. Those that [compute on data](../ledger/computing-hand-models.md) keep
  a theorem at ?.
- That the [API policies](../ledger/policies.md) accept the inputs they should:
  each limit there cites its source.
- For the theorems that rest on `bv_decide`, the bitsliced AES's among them,
  Lean's compiler: each call adds an axiom that the compiled LRAT checker
  accepted a SAT solver's certificate. cake_lpr rechecks each certificate
  against the regenerated CNF, so the compiled bit-blaster and CNF generator
  stay trusted but Lean's LRAT checker does not, as
  [`bv_decide` certificates](ledger.md#bv_decide-certificates) describes.
- That [HaclHashSpec](../Rind/HaclHashSpec.lean) faithfully transcribes the
  pinned HACL* padding, block processing and output for SHA-1, SHA-256 and
  MD5, using Cryptol for SHA-256 compression. Lean proves the three hashes
  equal to `Exec.HashSpec` and connects the HOL Light SHA-1 block via `block_words`.
- That `Rind/Exec/HashSpec.lean` transliterates RFC 8018;
  its HMAC and HKDF rest instead on
  [HACL*'s agile specs](ledger.md#hacl-agile-hmac-and-hkdf).
- That `Rind/HaclHpke.lean` transliterates HACL*'s `Spec.Agile.HPKE.fst` and `.fsti` at commit
  `f557259007db9933442dde10aa995c1b00bd3446` and proves Rind's RFC 9180 key schedule, nonces and export equal to it. Its
  ExtractAndExpand correspondence is limited to DHKEM(P-256, HKDF-SHA256) and DHKEM(X25519, HKDF-SHA256),
  while suite-ID encodings, DHKEM scalar derivations and draft-ietf-hpke-pq labeled SHAKE256 seed derivation
  remain awaiting grounding.
- **HOL Light X25519 definition equivalence.** The s2n-bignum X25519 and
  X25519-base routine contracts on x86_64 and aarch64 and
  `X25519_NEON_SUBROUTINE_CORRECT` on armv7 state HOL Light's
  [`rfcx25519(k,q)`](https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/x25519.ml#L608), which their axioms read as
  Lean's `rind.spec.rfcx25519 k q`, which runs HOL Light's ladder and
  divides in `ZMod`, where HOL Light's `inverse_mod` makes a choice.
  `rind.spec.hol.rfcx25519_eq` in
  [`Rind/X25519Ladder.lean`](../Rind/X25519Ladder.lean) proves the two equal
  for all numbers, so what stays trusted is that
  [`Rind/HolX25519.lean`](../Rind/HolX25519.lean) transliterates `rfcx25519`,
  the definition of the `purex25519` it applies,
  [`purex25519_def`](https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/x25519.ml#L349), and the
  [`montgomery_xzdouble` and `montgomery_xzdiffadd`](https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/xzprojective.ml#L29)
  that defines its ladder with, over `integer_mod_ring p_25519` with the
  operations
  [`INTEGER_MOD_RING_CLAUSES`](https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/Library/ringtheory.ml#L16974) states.
  HOL Light proves, as its theorem `purex25519`, that this is the
  x-coordinate of the scalar multiple over the field's extension by the
  square root of 2, whose points cover curve25519 and its twist.
  `rind.spec.rfcx25519_eq_ladder` proves the spec RFC 7748's ladder with
  conditional swaps, as Beneficial AI Foundation states it, through which
  `vgX25519_eq_rfcx25519` and `dalekX25519_eq_rfcx25519` hold for all
  numeric inputs.
- The restatement of each s2n-bignum, mlkem-native, and aws-lc-verification
  theorem, and of each of rind's own HOL Light theorems, as an axiom, under the composition rule in the
  [verification epic](/quest/m2/verified/README.md#composition-rule), and on aarch64 the
  caveats aws-lc-verification lists for its NSym proof. It lets a
  group-membership fact a proof must decide be its defining equation, so
  `group_carrier p256_group` is the curve equation that HOL Light's
  [`P256_GROUP`](https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/nistp256.ml#L82)
  proves it is, and `group_carrier edwards25519_group` the one
  [`EDWARDS25519_GROUP`](https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/edwards25519.ml#L92)
  does. A function a proof must compute, such as `group_pow p256_group`, is
  its HOL Light definition, transliterated, rather than opaque, so `nist.add`,
  `nist.pow`, and `nist.inv` in `Rind/Spec.lean` are trusted to be
  `weierstrass_add`, `group_pow`, and `ring_inv` on each NIST curve's group,
  and `edMul` and `edPow` in `Rind/Ed25519.lean` `edwards_add` and
  `group_pow` on `edwards25519_group`.
- That `Rind/SymCrypt/Sha3.lean` is FIPS 202, as SymCrypt's authors state,
  and that `Rind/Exec/Keccak.lean` transliterates s2n-bignum's `keccak_spec.ml`,
  in which the Keccak-f axioms state their results.
- That `Rind/SymCrypt/MlKem.lean` is FIPS 203, as SymCrypt's authors state,
  and that `Rind/S2nMlKem.lean` transliterates the s2n-bignum ML-KEM specs it
  names.
- That `Rind/XWing.lean` transliterates draft-connolly-cfrg-xwing-kem at the
  commit it cites.
- That `Rind/MlKemPacking.lean`'s `numOfWords` and `wordsOfNum`
  transliterate s2n-bignum's `num_of_wordlist` and `wordlist_of_num`, and its
  `compressD` mlkem-native's `compress_d`, in which the ML-KEM routines'
  axioms state their results.
- That `admin/prove`'s text comparison of aarch64's rejection-sampling table
  with s2n-bignum's reads both correctly.
- That `Rind/S2nGcm.lean` and `Rind/S2nGcmAe.lean` transliterate the
  s2n-bignum AES, GHASH, GCM, and key-schedule specs they name, and
  `Rind/Armv7/AesSpec.lean` rind's `armv7/aesv8_spec.ml`,
  `armv7/aes_ctr32_spec.ml`, `armv7/aes_hw_cbc_encrypt.ml`'s CBC chaining,
  `armv7/aes_cipher_spec.ml`, `common/fips197_192.ml`,
  `armv7/bsaes_schedule.ml`, `vpaes_encrypt.ml`'s `vpaes_schedule`,
  `armv7/vpaes_set_decrypt_key.ml`'s `aes_fips_dec_keys`,
  `vpaes_decrypt_key_to_bsaes.ml`'s `vpaes_dec_schedule`,
  `bsaes_cbc_encrypt.ml`'s `bsaes_cbc_prev`, `bsaes_ctr32.ml`'s
  `bsaes_ctr32_stream`, and s2n-bignum's `aese`, `aesmc`,
  `aes_shift_rows`, and `aes_mix_columns`, and `Rind/Armv7/AesInverseTables.lean`
  s2n-bignum's `aesd`, `aesimc`, `aes_inv_shift_rows`, and the inverse
  `MixColumns` word.
- That `Rind/Exec/Fips256.lean` and `Rind/Exec/Fips512.lean` restate
  cryptol-specs' `processBlock_Common` for SHA-256 and SHA-512 respectively,
  `Rind/Sha2.lean` restates its SHA-512, `Rind/Exec/S2nSha256.lean` and
  `Rind/Exec/S2nSha512.lean` transliterate s2n-bignum's SHA-256 and SHA-512 specs,
  `Rind/HolSha1.lean` rind's HOL Light SHA-1 spec, `sha1_spec.ml`, and
  `Rind/S2nChaCha20Poly1305.lean` rind's HOL Light ChaCha20-Poly1305 spec.
- That `Rind/Rsa.lean` transliterates RFC 8017's RSASSA-PKCS1-v1_5 signing
  and verification, RSAES-OAEP encryption and decryption, and RSASP1 and RSADP
  by the CRT. `Rind/RsaPssHacl.lean` proves its RSASSA-PSS equal to
  `Rind/Hacl/RsaPss.lean`'s, signing for keys that meet RFC 8017's
  relations with prime factors, whose CRT operation `Rind/RsaCrt.lean` proves
  equal to `m^d mod n`.
- That `Rind/HaclAes.lean` transliterates HACL*'s AES-128 and AES-256
  encryption and CTR from `Spec.AES`, `Spec.GaloisField`, `Spec.Agile.Cipher`
  and `Spec.Agile.CTR`, including the loops and byte conversions from
  `Lib.LoopCombinators`, `Lib.Sequence` and `Lib.ByteSequence` at
  [f557259007db](https://github.com/hacl-star/hacl-star/tree/f557259007db9933442dde10aa995c1b00bd3446).
- That `Rind/CryptolAesKw.lean` transliterates cryptol-specs' `AES.cry`,
  `AESKeyWrap.cry` and `AESKeyWrapPadded.cry` at
  [fba861b858fc](https://github.com/GaloisInc/cryptol-specs/tree/fba861b858fc62e6f77e7bc033d81eff6c0af9df/Primitive/Symmetric/Cipher/Block),
  the revision aws-lc-verification
  [797302470c17](https://github.com/awslabs/aws-lc-verification/tree/797302470c17/SAW/proof/AES_KW)
  proves aws-lc's key wrap against, with the Cryptol primitives they use.
- That `Rind/Hacl/RsaPss.lean` transliterates HACL*'s `specs/Spec.RSAPSS.fst`
  and the library definitions it uses, at the commit it cites.
- That `Rind/HaclRfc8439.lean` transliterates HACL*'s
  `Spec.Chacha20.fst`, `Spec.Poly1305.fst`, and `Spec.Chacha20Poly1305.fst`
  at commit [f557259007db9933442dde10aa995c1b00bd3446](https://github.com/hacl-star/hacl-star/tree/f557259007db9933442dde10aa995c1b00bd3446),
  including its `Lib.ByteSequence` little-endian conversions; that
  `Rind/Spec.lean`'s remaining ChaCha20 header-protection mask, HChaCha20 and
  XChaCha20-Poly1305 transliterate RFC 9001 and draft-irtf-cfrg-xchacha-03,
  its ECDSA FIPS 186-5, and
  `Rind/Ed25519.lean` transliterates the HOL Light group and s2n-bignum's
  encoding and decoding of edwards25519 points, whose `ed25519_decode` picks
  by Hilbert's choice as Lean's `Classical.epsilon` does. `Rind/HaclEd25519.lean`
  transliterates HACL*'s `Spec.Ed25519.fst` at the same commit. HACL*'s
  cofactorless verifier accepts small-order points; rind's key API applies its
  own `edSmallOrderY` rejection, which `smallOrderY_iff` characterizes beside
  that spec.
- That `Rind/Vale.lean` transliterates Vale's AES and GF(2^128) specs and
  `hkeys_reqs_pub`, with the round functions Vale's AES spec assumes read as
  FIPS 197's, the S-box and `MixColumns` irreducible; that
  `Rind/AesInverse.lean` transliterates FIPS 197's equivalent inverse cipher,
  its inverse S-box and `InvMixColumns` irreducible; and that `Rind/Aes.lean`'s header
  mask is RFC 9001's, `Rind/AesModes.lean`'s CTR and CBC SP 800-38A's with
  RFC 5652's PKCS#7 padding, and `Rind/AesKw.lean`'s KW and KWP SP 800-38F's,
  proven equal to cryptol-specs' for AES-256 alone.
- That `Rind/X86_64/Simd.lean`'s intrinsics compute what their instructions do beyond the inputs they are tested on.
  For the carry-less product, `Rind/X86_64/Ghash.lean` proves the packed
  PCLMULQDQ result for every immediate against SymCrypt's `clmul64` at
  `c2e575ac`. Only the pure definition is imported. The lane selectors
  agree with upstream [x86_PCLMULQDQ](https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/x86.ml#L1333-L1342)
  by inspection.
  The vector and fuzz drivers compare PSHUFB at 128 and 512 bits against
  Rust byte indexing. These comparisons check memory order, not instruction
  decoding.
  `admin/simd-vectors.rs` runs each instruction on the checking
  machine's CPU, on every immediate it reads, zero and all-ones lanes, and
  random inputs from a fixed seed, and Lean checks each model gives the
  same. `admin/avx512-vectors.rs` does the same for the
  AVX-512, VAES, and VPCLMULQDQ ones, committed as
  `Rind/X86_64/Avx512Vectors.lean`; `admin/prove` reruns it only on a CPU
  with those features, and fails if the output changed. The eight-way ML-KEM
  sampler's come last, after a marker line, and also need VBMI and VBMI2;
  without those, `admin/prove` compares through the marker. The AES models
  run the S-box and `MixColumns` as FIPS 197 computes them, bodies Lean
  evaluates while proofs keep the two opaque. All are tested on hardware,
  none under an emulator; `admin/prove` fails on a `core.core_arch` model it
  does not test.
- For `Rind/X86_64/Generated/S2n*.lean` and their AArch64 counterparts,
  the [generator's rules](generated-axioms.md#generated-axioms). These trust that loading an
  upstream proof file with `prove` admitting each goal prints the statement
  upstream proves, and that upstream's CI proves it. For rind's own proofs, and
  the [upstream ones a ✓ rests on](hol-light.md#replayed-upstream-proofs), the
  real proof run checks the statements instead. All rely on the TOML vocabulary, the conjuncts
  `DROPPED` lists, the Rust binding and the frame check.
- For the axioms in `Rind/Armv7/Generated/{HolLight,Aes,RsaMont}.lean`, the AArch32
  binding, `DROPPED` and frame rules and the vocabulary of
  `admin/hol-axioms-armv7`, over the statements `admin/prove hol-light armv7`
  checks it proved against the emitted code.
- For the Lean proofs of rind's assembly, VG's models, which
  `admin/prove vg` checks against the CPU, and rind's extension of them in
  `verified-garbage/RindIsa/`, its semantics and its encoder, which `admin/prove
  vg` checks the same way and `admin/prove lean` against the bytes rind's
  Linux build emits. On aarch64 only the contracts of VG's AES-GCM and ML-KEM
  routines, and constant-time theorems over VG's programs and rind's, read these
  models. The other functional proofs run on [Arm's Sail model](aarch64-sail.md).
- For both targets' ML-DSA products, the x86_64 row copy and multi-way Keccak,
  and aarch64's AES and P-521 select, one rule per target for how Rust enters
  assembly, what it relies on afterwards and how it reads the result:
  `Rind/CallDesc.lean` with
  `Rind/X86_64/SysV.lean` or `Rind/Aarch64/Aapcs64.lean`. Also
  `admin/assembly-wrapper-bindings`, which describes each call from its Rust
  operands. `SysVProof.lean` and `Aapcs64Proof.lean` prove that every
  description has an entry state and a result, and `Aapcs64Proof.lean` that a
  machine loaded with the code represents some entry of each call on Arm's Sail
  model. Without one, `SailRun` and `SailBlock` would hold vacuously. So no such
  rule is vacuous.
- For VG's aarch64 routines other than AES-GCM and ML-KEM, `Rind/CallDesc.lean`
  with `Rind/Aarch64/VgCallLayout.lean`: how Rust enters the machine loaded with a
  routine, its callees and its tables, and how it reads the result. `VgWitness.lean`
  proves that every call their rules admit has an entry state and a result. They cover a
  link whose calls between VG's routines use no veneer, which `admin/linked-words`
  checks of rind's own link.
  The other calls keep the bindings below until they move to `CallDesc`.
- For the wrapper axioms under `Generated/`, that the quoted Rust call runs
  the byte-checked program with the binding's ABI and argument and result
  layout. `Rind/AssemblyAxiom.lean` reads the checked theorem's entry and exit
  conditions and matches them against the binding before substituting the
  arguments and result for the typed memory observations. The binding
  assumes Rust's borrow and ABI give the required separation, stack, and
  regions at entry. `admin/prove lean` checks the Rust quotes and the
  calls' ABI and symbols against the callees' signatures.
  `admin/assembly-wrapper-bindings` resolves each Rust operand and supplies
  its ABI register and wrapper argument to the Lean generator. For x86_64 aws-lc P-256
  it checks that both RDI and RSI receive the mutable Jacobian pointer
  and RDX receives the affine pointer. The statements
  for `bn_mulx4x_mont` and `chacha20_ctr32_ssse3_4x` take `LinuxBuild`.
  For the remaining
  wrappers, `admin/apple-bytes` checks the Apple assembly against the
  GNU/Linux build where present. Apple omits scalar SHA-256.
  On other non-Apple AArch64 targets, the contract relies
  on the shared Linux assembly and AAPCS64 convention. The proof run
  compares both generated directories against the committed files owned by
  the Lean assembly generator, including when Lake reused the proof.
- That rind's inline assembly is s2n-bignum's, aws-lc's, and Vale's object
  code, as for `benchmarks/verified.toml`'s other entries, except where a
  proof in `hol-light/` or a Lean proof above covers the bytes rind's build
  emits. For those, HOL
  Light's kernel and s2n-bignum's instruction models, as for s2n-bignum's
  own theorems, with the fork's additions to the x86 model, from
  awslabs/s2n-bignum#450 and rind's own, which
  `admin/prove cosim` checks against the CPU as s2n-bignum checks its own.
- For X25519 and Ed25519 on armv7 and the portable backend
  (including microcontrollers), BAIF's `RustAx.subtle` contract and the
  translation and patches `admin/prove dalek` checks against the crates.io
  release. For the 64-bit backend this includes folding `SIXTEEN_P` to literal
  limbs and trusting rustc's compile-time equality check. The ordinary
  portable Ed25519 caller translation is shared across limb widths and assumes
  the Rust above dalek is width-independent. The microcontroller callers
  are translated separately. X25519 agreement, including its use in portable X-Wing, also relies on BAIF's
  `RustAx.zeroize`. For X25519's NEON
  ladder, the fork's AArch32 model in `aarch32/`, which `admin/prove cosim`
  checks against qemu-arm.
- The translation ignores drops, which here wipe keys and keyed state and
  restore CPU state, and computes nothing an output
  depends on.

## Upstream foundations

A ✓ may rest on these, each publicly maintained with named human reviewers.
The last column samples 20 pull requests merged by rind's pin, the latest
updated ones on GitHub as of 2026-12-23: how many someone other than the author
approved, and who did most often. It is thinnest for Lean, fiat-crypto,
sail-arm and SymCrypt.

| Foundation | Owner | Revision, and what pins it | Review evidence |
|---|---|---|---|
| Lean | Lean FRO | [v4.36.0](https://github.com/leanprover/lean4/tree/v4.36.0), `proofs/lean-toolchain` | 3 of 20 approved; 4 of 20 merged by another maintainer (`TwoFX`, `hargoniX`, `Kha`) |
| Mathlib | Lean community | [fc4f59e577fe](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), `proofs/lake-manifest.json` | bors merges only what a [listed maintainer](https://leanprover-community.github.io/teams/maintainers.html) approves, so GitHub shows its pull requests as closed |
| Aeneas | AeneasVerif | [b434e6e83413](https://github.com/AeneasVerif/aeneas/tree/b434e6e83413c88a359dd15a2068885ccc4744c2), `proofs/lakefile.toml` and `flake.nix` | 11 of 20 approved (`sonmarcho`, `oliver-butterley`, `Nadrieril`); 18 of 20 merged by another maintainer |
| Charon | AeneasVerif | [d8d7ce8db0d3](https://github.com/AeneasVerif/charon/tree/d8d7ce8db0d39b017f79d139ecf838134e22c14e), Aeneas's `charon-pin` | 7 of 20 approved (`Nadrieril`, `N1ark`) |
| Kraken | AeneasVerif | [2d43729d743c](https://github.com/AeneasVerif/kraken/tree/2d43729d743c5c28a1f66ccb71de275c95ddcc2e), `proofs/lakefile.toml` | 19 of 20 approved (`zrlk`, `protz`, `miriampolzer`) |
| Arm ASL via Sail | REMS, from Arm's published ASL | [329d5009fe33](https://github.com/rems-project/sail-arm/tree/329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8), `admin/import-sail` | 1 of all 8 approved; 6 of 8 merged by another maintainer (`bacam`, `bauereiss`, `Alasdair`) |
| HOL Light | John Harrison | [a4e3638841f8](https://github.com/jrh13/hol-light/tree/a4e3638841f84c246c7fd58f092f1f2734a0514d), `flake.nix` | 9 of 20 approved, and `jrh13` merged all 20 |
| s2n-bignum | AWS | [aa59eba476b9](https://github.com/awslabs/s2n-bignum/tree/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0), `thirdparty/s2n-bignum/RIND.md`, which lists the files rind's fork changes | 9 of 20 approved (`hanno-becker`, `jargh`, `aqjune-aws`) |
| mlkem-native | Post-Quantum Cryptography Alliance | [e03f864b922a](https://github.com/pq-code-package/mlkem-native/tree/e03f864b922a3162f31f32d62b49080a4ad9919c), `admin/import-mlkem-native` | 20 of 20 approved (`hanno-becker`, `mkannwischer`) |
| HACL* and Vale | Project Everest | [f557259007db](https://github.com/hacl-star/hacl-star/tree/f557259007db9933442dde10aa995c1b00bd3446), `admin/import-hacl` | 19 of 20 approved (`R1kM`, `msprotz`, `protz`) |
| fiat-crypto | MIT | [67316f05d771](https://github.com/mit-plv/fiat-crypto/tree/67316f05d771f7f2db62beede59e9b56406a9efd), `admin/import-fiat` | 1 of 20 approved; 9 of 20 merged by another maintainer (`JasonGross`, `andres-erbsen`) |
| aws-lc-verification | AWS | [797302470c17](https://github.com/awslabs/aws-lc-verification/tree/797302470c1703cbb1a3a6fa98daffef0bfd3d80), `admin/import-proof-quotes` | 20 of 20 approved (`andrewhop`, `justsmth`, `torben-hansen`) |
| SymCrypt | Microsoft | [c2e575ace0ea](https://github.com/microsoft/SymCrypt/tree/c2e575ace0ea4b6b7a4184c1f19b81d1d5b2b5be), each file's header, and its digest in `admin/lean_foundations.py` | Microsoft reviews it internally: its commits name a merged pull request GitHub does not have |

[nanoda](https://github.com/kixel-ai/nanoda) and
[con-leche](https://github.com/leanprover/con-leche) recheck the Lean proofs on
a schedule. No ✓ rests on them.
