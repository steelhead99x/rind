## Trust base

Beyond Lean's kernel and the [upstream foundations](#upstream-foundations), the
items below make up Rind's trusted computing base. Every non-standard Lean
`axiom` a proof reaches must be allowlisted in `proofs/allowed-axioms.jsonl`
and is published verbatim on [Foundations & Axioms](https://rind.kixel.me/foundations)
and each proof's `/verified/<id>` page. Non-upstream trust-base dependencies
(Arm Sail ISA `¹`, cosimulated x86-64 ISA `²`, ABI call axioms `³`,
Rind-authored specs `⁴`, Rind/forked HOL Light proofs `⁵`, SIMD/Rust hand
models `⁶`) are disclosed mechanically via `TRUST_FOOTNOTES` in
[`admin/lean_foundations.py`](../../admin/lean_foundations.py)
([axioms and footnotes](../../CONTRIBUTING.md#axioms-and-footnotes)).

`admin/prove` runs on Linux, and its `lean` target also runs on aarch64 macOS.

The `prove` shell's slean elaborates proof terms. Its kernel has no say in
a ✓. Stock Lake computes the repository import closure and builds every
upstream dependency, executable, checker import and `#guard` test. Proofs
that use a checker definition import the same stock file that the checker
executes. Replay sees only the selected modules from each build. The witness
and calling-rule commands leave no proof term, so stock Lean also elaborates
their source files against that view, with executable IR from stock alone.
Source files containing `example` or `#guard` commands follow the same stock
re-elaboration path because those checks leave no declaration for kernel replay
to inspect.
`#guard_msgs` runs only where its module is elaborated, which for a proof is
slean. Its pinned axiom lists catch drift early, but the replay's axiom audit
decides what a proof may use.
Stock Lean checks each declaration in a fresh kernel or reuses a successful replay keyed by
the compiled module and its imports. The axiom audit, compiler override
audit and certificate extraction read the same proof files. A scoped build
without replay confers no verdict.

What is said below of the code rind's build emits holds for its Linux ELF builds, which
`admin/prove-bytes` and the drop-glue proofs read, and for the assembly in its Mach-O ones that
`admin/apple-bytes` checks against them. It never holds for Windows' PE/COFF builds, whose object
code nothing compares with the proofs. On Windows x86_64 the AVX2 SHA-256 and SHA-512 are OpenSSL's Win64 flavor, which no
proof covers, so there `admin/win64-stack` checks only that the assembly keeps off the memory below
the stack pointer.

- Charon and Aeneas's translation, and Aeneas's models of `core`, with
  the models in `Rind/Core/`.
- That each hand model computes what the Rust it quotes does. They add no
  axiom. Those that [compute on data](https://rind.kixel.me/rigor/computing-hand-models) and
  the rest alike give a ✓ footnote `⁶`.
- That the [API policies](https://rind.kixel.me/rigor/policies) accept the inputs they should:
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
  `f557259007db9933442dde10aa995c1b00bd3446`, with `dh` and `secret_to_public` from `Spec.Agile.DH.fst`, and proves
  Rind's RFC 9180 key schedule, nonces and export equal to it. HACL*'s only KEMs are DHKEM(P-256, HKDF-SHA256) and
  DHKEM(X25519, HKDF-SHA256). `Dhkem256` in `Rind/Exec/HpkeSpec.lean` names their suite IDs, ExtractAndExpand and scalar
  derivation, which it proves equal to HACL*'s, and `Rind/X86_64/HpkeHacl.lean` proves that Rind's encapsulation,
  decapsulation, key derivation, base-mode setup and export-only setup under them are HACL*'s. The same definitions for P-384, P-521 and
  draft-ietf-hpke-pq remain awaiting grounding.
  HACL* and Rind also differ where no theorem reaches: HACL*'s `derive_key_pair` takes at least 32 bytes of input and
  Rind takes fewer, and HACL*'s sequence number has 96 bits where Rind's has 64.
- That `Rind/HaclCurve25519.lean` transliterates HACL*'s
  [`specs/Spec.Curve25519.fst`](https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.Curve25519.fst).
  It proves its `scalarmult` equal to HOL Light's `rfcx25519`, below, on every scalar and u-coordinate.
- **HOL Light X25519 definition equivalence.** The s2n-bignum X25519 and
  X25519-base routine contracts on x86_64 and aarch64 state HOL Light's
  [`rfcx25519(k,q)`](https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/EC/x25519.ml#L608), which their axioms read as
  Lean's `rind.spec.rfcx25519 k q`, which runs HOL Light's ladder and
  divides in `ZMod`, where HOL Light's `inverse_mod` makes a choice.
  `rind.spec.hol.rfcx25519_eq` in
  [`Rind/X25519Ladder.lean`](../Rind/X25519Ladder.lean) proves the two equal
  for all numbers, so what stays trusted is that
  [`Rind/HolX25519.lean`](../Rind/HolX25519.lean) transliterates `rfcx25519`,
  the definition of the `purex25519` it applies,
  [`purex25519_def`](https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/EC/x25519.ml#L349), and the
  [`montgomery_xzdouble` and `montgomery_xzdiffadd`](https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/EC/xzprojective.ml#L29)
  that defines its ladder with, over `integer_mod_ring p_25519` with the
  operations
  [`INTEGER_MOD_RING_CLAUSES`](https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/Library/ringtheory.ml#L22226) states.
  HOL Light proves, as its theorem `purex25519`, that this is the
  x-coordinate of the scalar multiple over the field's extension by the
  square root of 2, whose points cover curve25519 and its twist.
  `rind.spec.rfcx25519_eq_ladder` proves the spec RFC 7748's ladder with
  conditional swaps, through which `vgX25519_eq_rfcx25519` holds for all
  numeric inputs, and so do the X25519 theorems of the portable backend.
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
  `nist.pow`, and `nist.inv` in `Rind/Spec/Nist.lean` are trusted to be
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
- That `Rind/S2nGcm.lean` transliterates the s2n-bignum AES, GHASH, and GCM
  specs it names.
- That `Rind/Exec/Fips256.lean` and `Rind/Exec/Fips512.lean` restate
  cryptol-specs' `processBlock_Common` for SHA-256 and SHA-512 respectively,
  `Rind/Sha2.lean` restates its SHA-512, `Rind/Exec/S2nSha256.lean` and
  `Rind/Exec/S2nSha512.lean` transliterate s2n-bignum's SHA-256 and SHA-512 specs,
  and `Rind/HolSha1.lean` FIPS 180-4's SHA-1 block function.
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
- That `Rind/HaclP256.lean` transliterates HACL*'s
  [`specs/Spec.P256.fst`](https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.P256.fst)
  and the constants and byte conversions of `Spec.P256.PointOps.fst`, for ECDSA,
  ECDH and SEC 1 points on P-256, with Mathlib's group of points for its
  projective formulas. `Rind/X86_64/P256Hacl.lean` proves the encodings and ECDH
  the P-256 theorems state equal to it.
- That `Rind/AfpSec1.lean` transliterates the point encodings, key pairs, ECDH
  and ECDSA of the Archive of Formal Proofs'
  [`SEC1v2_0.thy`](https://github.com/isabelle-prover/mirror-afp-devel/blob/0e7ecfb4006aeae4b694816c1d291a710c4367ab/thys/Crypto_Standards/SEC1v2_0.thy),
  with the number, curve and root definitions they use, for P-384 and P-521.
  `Rind/X86_64/NistAfp.lean` proves what those curves' theorems state equal to it.
- That `Rind/EverParseDer.lean` transliterates the DER parsers of EverParse's
  [ASN1*](https://github.com/project-everest/everparse/tree/de81a0f33893b61309ee78c583f47bf35b7648e8/src/ASN1)
  and its `subjectPublicKeyInfo`, with the LowParse combinators they use.
  `Rind/Der/X690.lean` proves every DER reader of rind's equal to it for
  documents of up to 65539 bytes, the longest they read. EverParse has only
  `subjectPublicKeyInfo`, so the schemas of PKCS#1, PKCS#8, SEC 1, ML-DSA and
  ECDSA values over it are rind's own. Any ✓ stated over
  them carries footnote `⁴`.
- That `Rind/HaclRfc8439.lean` transliterates HACL*'s
  `Spec.Chacha20.fst`, `Spec.Poly1305.fst`, and `Spec.Chacha20Poly1305.fst`
  at commit [f557259007db9933442dde10aa995c1b00bd3446](https://github.com/hacl-star/hacl-star/tree/f557259007db9933442dde10aa995c1b00bd3446),
  including its `Lib.ByteSequence` little-endian conversions; that
  `Rind/Exec/ChaCha.lean`'s `headerProtectionMask`, `hchacha20` and `xchacha`,
  each a line or two that `Rind/HaclRfc8439.lean` also states over those
  functions, transliterate RFC 9001 and draft-irtf-cfrg-xchacha-03, which HACL*
  does not specify; that `Rind/Spec/Nist.lean`'s ECDSA transliterates FIPS 186-5, and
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
  For the carry-less product, `Rind/X86_64/Lanes512.lean` proves each lane of
  VPCLMULQDQ's result, for every immediate, SymCrypt's `clmul64` at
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
  with those features, and fails if the output changed. The AES models
  run the S-box and `MixColumns` as FIPS 197 computes them, bodies Lean
  evaluates while proofs keep the two opaque. All are tested on hardware,
  none under an emulator; `admin/prove` fails on a `core.core_arch` model it
  does not test.
- For `Rind/X86_64/Generated/S2n*.lean` and their AArch64 counterparts,
  the [generator's rules](hol-light.md#axioms-generated-from-hol-light). These trust that loading an
  upstream proof file with `prove` admitting each goal prints the statement
  upstream proves, and that upstream's CI proves it. For rind's own and forked
  proofs (footnote `⁵`), the real proof run checks the statements instead. All rely on the TOML vocabulary, the conjuncts
  `DROPPED` lists, the Rust binding and the frame check.
- For the Lean proofs of rind's assembly, VG's models, which
  `admin/prove vg` checks against the CPU, and rind's extension of them in
  `verified-garbage/RindIsa/`, its semantics and its encoder, which `admin/prove
  vg` checks the same way and `admin/prove lean` against the bytes rind's
  Linux build emits. On aarch64 only the contracts of VG's ML-KEM
  routines, and constant-time theorems over VG's programs and rind's, read these
  models. The other functional proofs run on [the ArmPilot model](aarch64-sail.md).
- For both targets' ML-DSA products, x86_64's row copy, multi-way Keccak, AVX2 RSA
  products, SSSE3 ChaCha20, one-pass ChaCha20-Poly1305, SSSE3 and AVX SHA-256,
  VPAES, VAES key setup, VAES CBC and the VAES AES-GCM updates,
  and aarch64's P-521 select, AES instructions, VPAES, one-pass AES-GCM,
  NEON ChaCha20-Poly1305, GHASHes, SHA-1, SHA-256, RSA products and `R² mod n`, and
  VG's aarch64 SHA-512, ChaCha20, ChaCha20-Poly1305 and P-384, VG's x86_64
  AES-CTR, ChaCha20, ChaCha20-Poly1305, Poly1305, HMAC-SHA-2 key setups, Curve25519 and RSA, which run on VG's own model, and aarch64's
  mixed additions and 16-byte comparison, one rule per target for how Rust
  enters assembly, what it relies on afterwards and how it reads the result:
  `Rind/CallDesc.lean` with
  `Rind/X86_64/SysV.lean` (including `CallDesc.callWith` for a returned integer
  or dropped local scratch), or `Rind/Aarch64/Machine.lean`,
  `Rind/Aarch64/Aapcs64.lean` and, for a returned integer, a dropped buffer or a
  repeated pointer, `Rind/Aarch64/Aapcs64Result.lean`. Also
  `admin/assembly-wrapper-bindings`, which describes each call from its Rust
  operands, and `admin/vg-bridges` for VG's routines, which takes the returned type
  from the Rust declaration. `SysVProof.lean`, `Aapcs64Possible.lean` and
  `Aapcs64ResultProof.lean` prove that every
  description has an entry state and a result, on aarch64 a machine loaded with
  the code, so no such rule is vacuous.
- For x86_64's AES-NI key schedules, single blocks and three-, five- and eight-block
  CTR, the same rule as `sysv_x86_64_call.aesni`, for the calls
  `Rind/X86_64/Generated/AesNiLinked.lean` describes and no other. As for every
  function and block `rind_isa` compares, `standalone` in `admin/prove_lib/asm.py`
  fails unless each is naked or `#[inline(never)]`, so LLVM copies none into its
  callers, past the comparison.
- The x86_64 Montgomery calls in `Rind/X86_64/Generated/MontLinked.lean` that
  set `SysV.CallDesc.limit` to `some (2 ^ 63)` assume a lower-half user-space
  virtual address layout. For every read and write range in the entry state,
  the base address plus its byte length must be strictly below `2 ^ 63`.
  This is a platform assumption that the Rust types alone cannot establish.
- For those aarch64 calls, the words in `Rind/Aarch64/Release/`, which the rule
  names in place of a program and an encoder. `admin/prove lean` compares each file
  with the release build through `admin/aarch64-words`. The rule covers a link whose
  calls between these routines use no veneer, which `admin/linked-words` checks of
  rind's own link.
- For x86_64 scalar SHA-1, SHA-256 and SHA-512, the scalar Montgomery product, and
  two kinds of `asm!` block, the 16-byte comparison and the P-256 and P-384 mixed additions,
  `Rind/X86_64/Kraken/Call.lean` states how Rust calls the code in `Rind/X86_64/Release/`. [The calling rule](../Foundations/Isa/README.md#calls-from-rust)
  describes how GNU objdump and Kraken's parser pair instructions with bytes.
  The classifier checks the Kraken revision against `PINNED_UPSTREAM` in
  `admin/lean_foundations.py`.
- `admin/assembly-wrapper-bindings` also checks, by name and not in Lean, that
  only `new` makes the `VpaesKey` that aarch64's AES, AES-GCM and HPKE theorems
  speak of. The statement for `bn_mulx4x_mont` takes `LinuxBuild`. For the remaining
  wrappers, `admin/apple-bytes` checks the Apple assembly against the
  GNU/Linux build where present. Apple omits scalar SHA-256.
  On other non-Apple AArch64 targets, the contract relies
  on the shared Linux assembly and AAPCS64 convention. The proof run
  compares both generated directories against the committed files owned by
  the Lean assembly generator, including when Lake reused the proof.
- That rind's inline assembly is s2n-bignum's, aws-lc's, and Vale's object
  code, as for `benchmarks/verified/`'s other entries, except where a
  proof in `hol-light/` or a Lean proof above covers the bytes rind's build
  emits. For those, HOL
  Light's kernel and s2n-bignum's instruction models, as for s2n-bignum's
  own theorems, with the fork's additions to the x86 model, from
  awslabs/s2n-bignum#450 and rind's own, which
  `admin/prove cosim` checks against the CPU as s2n-bignum checks its own.
- For X25519 and Ed25519 on the portable backend
  (including microcontrollers), and portable X-Wing's X25519, fiat-crypto's Coq synthesis
  lemmas for its field and scalar arithmetic, which the `Fiat` and `FiatScalar` modules restate as
  axioms at each limb width. `admin/prove quotes` checks each one's quoted contract against the
  imported Rust. Trust fiat-crypto's Rust printer, `admin/import-fiat`'s edits and the
  restatements. Ed25519 is translated on 64-bit limbs, and on 32-bit ones over the ordinary SHA-512
  (`Portable/Edwards32`) and the microcontrollers' rolled one (`Mcu/Edwards`). The portable X25519 is
  translated on 64-bit limbs only, so no theorem covers it on 32-bit ones.
- The translation ignores drops, which here wipe keys and keyed state and
  restore CPU state, and computes nothing an output
  depends on.
- For microcontrollers, that Rust built for `armv7a-none-eabi` computes what it
  does on the other 32-bit portable targets. `admin/prove` translates
  `Rind/Mcu/` from that target with the portable backend and its 26-bit
  Poly1305 forced on, which only `aead::Sealer` ships on 32-bit targets. These
  proofs do not reach wasm32's SHA-256, or the 16-bit half products
  `rind_mul16` builds that Poly1305's limb products from.

A theorem about translated Rust states the result, not the timing. So the
RSA-OAEP decoding theorem does not say that the padding scan reads every byte,
though the Rust does.

## Upstream foundations

These upstream projects are publicly maintained with named human reviewers.
A ✓ may rest on them within the scope below.
**Arm ASL via Sail** is a source for Rind's unaudited AArch64 model, `ArmPilot`.
A ✓ that relies on that model carries footnote `¹`, which
[three conditions](aarch64-sail.md#the-aarch64-sail-pilot) would retire.

`AUDITED_FOUNDATIONS` in [`admin/lean_foundations.py`](../../admin/lean_foundations.py)
lists them, and `admin/ledger fix` renders the table with the revisions rind pins.

<!-- admin/ledger foundations: begin -->

| Foundation | Owner | Revision | Pinned in | Scope |
|---|---|---|---|---|
| Lean | Lean FRO | [v4.36.0](https://github.com/leanprover/lean4/tree/v4.36.0) | `proofs/lean-toolchain` |  |
| Mathlib | Lean community | [fc4f59e577fe](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | `proofs/lake-manifest.json` | The revision Aeneas requires |
| Aeneas | AeneasVerif | [b434e6e83413](https://github.com/AeneasVerif/aeneas/tree/b434e6e83413c88a359dd15a2068885ccc4744c2) | `proofs/lakefile.toml` | `flake.nix` takes the same revision's release |
| Charon | AeneasVerif | [d8d7ce8db0d3](https://github.com/AeneasVerif/charon/tree/d8d7ce8db0d39b017f79d139ecf838134e22c14e) | `admin/lean_foundations.py` | The release bundles Charon at the revision in Aeneas's `charon-pin` |
| Kraken | AeneasVerif | [2d43729d743c](https://github.com/AeneasVerif/kraken/tree/2d43729d743c5c28a1f66ccb71de275c95ddcc2e) | `proofs/lakefile.toml` |  |
| Arm ASL via Sail | REMS, from Arm's published ASL | [329d5009fe33](https://github.com/rems-project/sail-arm/tree/329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8) | `admin/import-sail` | Source for Rind's AArch64 `ArmPilot` slice, cosimulated against hardware and QEMU (footnote ¹) |
| HOL Light | John Harrison | [a4e3638841f8](https://github.com/jrh13/hol-light/tree/a4e3638841f84c246c7fd58f092f1f2734a0514d) | `flake.nix` | Upstream runs the s2n-bignum and mlkem-native proofs; rind replays only its own and forked ones |
| s2n-bignum | AWS | [8426974d94b1](https://github.com/awslabs/s2n-bignum/tree/8426974d94b1d64539658dffcba70ae8eca135f0) | `thirdparty/s2n-bignum/RIND.md` | Forked proofs and routines listed in `RIND.md` carry footnote ⁵ |
| mlkem-native | Post-Quantum Cryptography Alliance | [7665bc06b6a3](https://github.com/pq-code-package/mlkem-native/tree/7665bc06b6a3e7ed83b76fefa6bb16d7dc8f5613) | `admin/import-mlkem-native` |  |
| HACL\* and Vale | Project Everest | [f557259007db](https://github.com/hacl-star/hacl-star/tree/f557259007db9933442dde10aa995c1b00bd3446) | `admin/import-hacl` |  |
| fiat-crypto | MIT | [67316f05d771](https://github.com/mit-plv/fiat-crypto/tree/67316f05d771f7f2db62beede59e9b56406a9efd) | `admin/import-fiat` |  |
| aws-lc-verification | AWS | [797302470c17](https://github.com/awslabs/aws-lc-verification/tree/797302470c1703cbb1a3a6fa98daffef0bfd3d80) | `admin/import-proof-quotes` |  |
| SymCrypt | Microsoft | [c2e575ace0ea](https://github.com/microsoft/SymCrypt/tree/c2e575ace0ea4b6b7a4184c1f19b81d1d5b2b5be) | `proofs/Rind/SymCrypt/*.lean` | Its Lean specs, each file held to its digest in `admin/lean_foundations.py` |
| Archive of Formal Proofs | Its editors | [0e7ecfb4006a](https://github.com/isabelle-prover/mirror-afp-devel/tree/0e7ecfb4006aeae4b694816c1d291a710c4367ab/thys) | `proofs/Rind/AfpSec1.lean` | Only `Crypto_Standards` and `Elliptic_Curves_Group_Law`, and only at this commit |
| EverParse | Project Everest | [de81a0f33893](https://github.com/project-everest/everparse/tree/de81a0f33893b61309ee78c583f47bf35b7648e8/src/ASN1) | `proofs/Rind/EverParseDer.lean` | Only `src/ASN1`, over `src/lowparse`, and only at this commit |

<!-- admin/ledger foundations: end -->
