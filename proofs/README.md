# Proofs of rind's Rust

Lean proofs that rind's own Rust computes its specified result, composed with
the published proofs of the routines it imports, so that an operation's whole
computation is proven. [Charon](https://github.com/AeneasVerif/charon) and
[Aeneas](https://github.com/AeneasVerif/aeneas) translate the Rust to Lean, and
the theorems are about that translation.

`nix develop .#prove --command admin/prove`, which needs x86_64 Linux with
AVX2 (aarch64 macOS and native x86_64 Windows run `admin/prove lean`, as
[TESTING.md](../TESTING.md) describes), translates the Rust and checks
every proof against the translation, after the HOL Light proofs below and
`admin/prove bytes`, which checks that each imported routine those proofs
build on, from s2n-bignum, Vale, and aws-lc, is in rind's build the object
code its own proof is about. For x86_64's `bignum_mul_p521`, `admin/prove lean`
checks the HOL Light object and the built inline block against the two
programs of [the equivalence proof](Rind/X86_64/MulP521.lean).
The `prove` workflow runs all but the Lean
proofs nightly and on each push to main that changes rind's source or these
files. A failure gates no merge; it alerts, and a release publishes only once
those checks passed on the code it releases. The Lean proofs outgrew the
hosted runner's 90 minutes, so until a self-hosted runner checks them, run
`admin/prove lean` locally on a change that reaches them; no release publishes
until then. While editing a proof, `admin/prove lean
Rind.X86_64.AesGcm` (any Lean modules) builds only those modules and what they
import. It runs the translation and copy checks for the selected architectures.
Use bare `admin/prove lean` for the full suite, including Rust quotation checks
and fresh kernel replay.

`lakefile.toml` turns on Lake's artifact cache, which lives in the Lean
toolchain's directory under `~/.elan` and every checkout of a user shares, so
a new worktree hard-links, or across filesystems copies, the Mathlib and
Aeneas builds and the unchanged modules another checkout already fetched or
built rather than unpacking or building its own, `spec-server`'s compiled
objects and binary included. Lake finds that directory through elan, as in
the `prove` dev shell: a toolchain's `lake` run without elan on `PATH` keeps
a second cache in `~/.cache/lake` instead, unless `LAKE_CACHE_DIR` names the
first. The cache outlives the worktrees: uninstalling the old toolchain
after a bump with `elan toolchain uninstall` drops it, and `lake cache clean`
in `proofs/` empties it at any time, since each checkout keeps its own links
and its next build puts them back.

## TCB & Axiom Ledger

A Lean theorem here is as good as everything it trusts. Beyond Lean's kernel
and the lemmas Mathlib and Aeneas prove:

| Trusted | For | What checks it |
|---|---|---|
| Elaborators and tactics, Lean's, Mathlib's, Aeneas's, and `proofs/`'s own, which run arbitrary code | each declaration they add passed the kernel, since `#print axioms` and `Axioms.lean` read the environment they built | `admin/prove lean` replays the declarations of `Rind` and of the vendored dalek and VG modules it imports through a fresh kernel (`admin/kernel-replay.lean`), after checking the replay rejects `KernelReplayFixture.lean`'s theorem that skipped the kernel. The kernel checks each safe definition and theorem, and only the type of each axiom, which the `Axioms.lean` pins bound, `bv_decide`'s included; like `leanchecker`, it skips `unsafe` and `partial` definitions, which the kernel lets no safe declaration use. Mathlib's, Aeneas's, and other upstream modules are their CI's |
| Charon and Aeneas, with Aeneas's models of `core` and rind's in `Rind/Core.lean` and `Rind/CoreLittleEndian.lean` | the Lean translation computes what the Rust does; drops are ignored | upstream's tests and [differential tests against checked Rust](../admin/spec-tests) for rind's executable models |
| Hand models of Rust Aeneas cannot translate, below | each computes what the Rust it quotes does | `admin/prove` fails when a quote no longer matches the source; [the hand-model quest](/quest/m2/verified/aeneas-fn-pointers.md) retires them |
| Transliterated specs: FIPS 180-4, FIPS 205, RFCs, s2n-bignum's, Vale's, SymCrypt's, and VG's FIPS 204 | each is the standard it names | [`admin/spec-tests`](#the-spec-tests) runs each on published vectors and random inputs, but RFC 9381's, RFC 9497's, and RFC 9591's, whose vectors only the Rust tests run. For RFC 9180, `Rind/HpkeSpecTest.lean` checks Appendix A.1.1 with Lean `#guard`s |
| Contracts of routines rind adds to VG's, `verified-garbage/RindIsa/Spec/` | each states what a caller of the routine relies on, as VG's `Spec/` does | review; `RindIsa/Spec/Cbc.lean`'s decryption contract is VG's `aesDecryptContract` but for the key schedule it reads, which its `#guard`s check against the schedules rind's AES-NI decryption keys hold |
| Intrinsic models, `Rind/X86_64/Simd.lean` and `Rind/Aarch64/Neon.lean` | each computes what its instruction does | `admin/simd-vectors.rs`, `admin/neon-vectors.rs`, and `admin/avx512-vectors.rs` run it on hardware |
| Imported theorems restated as axioms, below | an upstream proof is about the Rust wrapper's arguments and result | each docstring cites the theorem at the pinned revision, [the composition rule](/quest/m2/verified/README.md#composition-rule) bounds what it says, `admin/prove quotes` checks the Vale, SAW, and NSym docstring excerpts and wrapper bindings, and for VG's, `admin/vg-binding` checks the theorem and routine binding; those under `Generated/` that `admin/hol-axioms` writes, [its rules](#generated-axioms) generate from the theorem's statement, and `admin/prove bytes` fails on any difference |
| HOL Light X25519 definition equivalence | HOL Light's `rfcx25519(k,q)` and Lean's `rind.spec.rfcx25519 k q` give the same number for the x86_64 and aarch64 s2n-bignum contracts and the armv7 `X25519_NEON_SUBROUTINE_CORRECT` contract, where `rind.spec.rfcx25519`, the X25519 spec on every target, is BAIF's vendored ladder | [Trust base](#trust-base) and [the spec tests](#the-spec-tests) |
| Assembly's object code | rind's build emits the instructions a proof is about, assembler and linker included | `admin/prove bytes`, `admin/prove lean`, and `admin/vg-bytes` compare the bytes |
| Instruction models: HOL Light's kernel, s2n-bignum's x86 and Arm models, VG's Lean models, rind's extensions | each instruction does what the CPU does | `admin/prove cosim` checks HOL Light and `admin/prove vg` checks Lean against the CPU, Intel SDE or qemu. Lean's x86_64 checks include directed inputs alongside random ones. The models are tested independently |
| Lean's compiler, where the constructs below appear | compiled code agrees with the kernel's | none |
| The CPU | it implements its architecture manual | none |

Lean's compiler, trusted beyond the kernel wherever one of these appears:

| Construct | Trusts |
|---|---|
| `bv_decide`, `bv_check` | each call adds an axiom that Lean's compiled LRAT checker accepted a SAT solver's certificate |
| `native_decide`, `decide +native` | each would add an axiom that Lean's compiled code evaluated a proposition as the kernel would; `admin/ledger` fails on any |
| `@[implemented_by]`, `@[extern]` | the compiler runs another definition than the one proofs use, as for the AES S-boxes' tables, which `sboxFast_eq` and `invSboxFast_eq` prove equal |

Which axioms each top-level theorem rests on, through every definition it
uses, `Rind/<Arch>/Axioms.lean` pins, so growing it fails the build. `admin/ledger`
groups them by source, by file, and names by declaration the seven Vale, SAW,
and NSym axioms whose upstream quotes `admin/prove quotes` checks. It fails CI
on a `sorry`, a `native_decide`, or an axiom its groups do not cover. It holds no counts, which would
go stale whenever another pull request lands first. [The trust base](#trust-base)
says what each trusted item is.

<!-- admin/ledger: begin -->
Lean axioms grouped by source. Each quoted upstream axiom is listed by declaration.

| Restates | Under `proofs/Rind/` | Checked |
|---|---|---|
| Vale's procedures for HACL\*'s AES-GCM | `X86_64/ValeAesGcm::counter_block_spec`, `X86_64/ValeAesGcm::gcm128_encrypt_opt_spec`, `X86_64/ValeAesGcm::gcm256_encrypt_opt_spec`, `X86_64/ValeAesGcm::gcm128_decrypt_opt_spec`, `X86_64/ValeAesGcm::gcm256_decrypt_opt_spec` | `admin/prove quotes` checks the docstring excerpts and wrapper bindings. `admin/prove bytes` checks the upstream pins and object code. |
| aws-lc-verification's SAW proof of SHA-512 (x86_64 AVX) | `X86_64/AwsLc::compress_avx_spec` | `admin/prove quotes` checks the docstring excerpts and wrapper bindings. `admin/prove bytes` checks the upstream pins and object code. |
| aws-lc-verification's NSym proof of SHA-512 (aarch64 scalar) | `Aarch64/AwsLc::compress_aligned_spec` | `admin/prove quotes` checks the docstring excerpts and wrapper bindings. `admin/prove bytes` checks the upstream pins and object code. |
| s2n-bignum's HOL Light theorems of its assembly, and rind's own of code it runs, generated from their statements | `Aarch64/Generated/S2nBignum` | published proofs, and rind's in `proofs/hol-light/`, whose committed statements `admin/prove hol-light` checks against the proven theorems; `admin/prove bytes` regenerates each axiom from its theorem's statement with `admin/hol-axioms`, whose vocabulary, dropped conjuncts, and frame check are trusted, fails on any difference, and checks rind's build emits the code they are about |
| s2n-bignum's, mlkem-native's and rind's HOL Light theorems of x86_64 assembly, generated from their statements | `X86_64/Generated/S2nBignum` | published proofs and rind's own, including its fork's `mlkem_reduce` and `mlkem_tobytes`, checked by `admin/prove hol-light` along with the committed statements of rind's proofs. `admin/prove bytes` checks the objects except for the P-521 multiply below and regenerates each axiom with `admin/hol-axioms`, trusting its vocabulary, dropped conjuncts, register checks, and the translations its `aes`, `sha` and `sampler` methods write for the AES modes, SHA-256's and SHA-512's block functions and the rejection samplers |
| s2n-bignum's BIGNUM_MUL_P521_SUBROUTINE_CORRECT and _SAFE, and correspondence of HOL Light runs with RindIsa | `X86_64/MulP521` | Trust the HOL execution projection and the cross-model axiom `Corresponds`. HOL starts with the original code including RET overlaid on RindIsa memory, disjoint from both inputs, the output, the frame and the return slot. RindIsa runs on the unmodified memory with the same address events excluding RET. Outside the released frame its final memory agrees with HOL after restoring the overlaid bytes. `admin/prove vg` cosimulates each distinct instruction of both programs. `admin/prove lean` matches the original plus RET to the HOL bytes and the replacement to the release block, then replays the equivalence and contract transfer |
| rind's AArch32 HOL Light theorems of its assembly, generated from their statements | `Armv7/Generated/HolLight` | rind's proofs in `proofs/hol-light/armv7/`, whose committed statements `admin/prove hol-light` checks against the proven theorems and the bytes rind's Linux build emits; `admin/prove bytes` regenerates each axiom from its theorem's statement with `admin/hol-axioms-armv7`, whose vocabulary, Rust bindings, and frame check are trusted, and fails on any difference |
| s2n-bignum's HOL Light theorems of its assembly, and rind's own of code it runs | `Aarch64/MlDsaRoutines`, `Aarch64/S2nBignum` | published proofs, and rind's in `proofs/hol-light/`, which `admin/prove hol-light` checks; `admin/prove bytes` checks rind's build emits the code they are about |
| s2n-bignum's HOL Light theorems of its ML-KEM routines, and mlkem-native's of its compression routines | `Aarch64/MlKemRoutines` | published proofs; `admin/prove bytes` checks rind's build emits the code they are about, and `admin/prove` that the tables rind passes are s2n-bignum's |
| pyca/verified-garbage's Lean theorems of its assembly | `Aarch64/VgAesGcm`, `Aarch64/VgAesGcmCt`, `Aarch64/VgChaCha20`, `Aarch64/VgChaCha20Poly1305`, `Aarch64/VgChaCha20Poly1305Ct`, `Aarch64/VgMlKem`, `Aarch64/VgP256`, `Aarch64/VgP384`, `Aarch64/VgPbkdf2`, `Aarch64/VgSha512`, `X86_64/VgAesCtr`, `X86_64/VgAesCtrCt`, `X86_64/VgAesGcm`, `X86_64/VgChaCha20`, `X86_64/VgChaCha20Poly1305`, `X86_64/VgCurve25519`, `X86_64/VgHmac`, `X86_64/VgMlKem`, `X86_64/VgMlKem768Ct`, `X86_64/VgP256`, `X86_64/VgP256Ct`, `X86_64/VgP384`, `X86_64/VgRsa` | published proofs; `admin/vg-binding` checks each axiom cites the theorem of its routine, and `admin/vg-bytes` that rind runs that routine's bytes |
| rind's Lean proof that its AVX-IFMA re-encoding of pyca/verified-garbage's X25519 exchange meets VG's contract, from VG's Lean theorem of its own, and VG's theorem of its Ed25519 verification, whose code the re-encoding is with VEX encodings | `X86_64/AvxIfmaCurve25519` | rind's proof in `proofs/verified-garbage/AvxIfma/` and published proofs; `admin/prove vg` builds the proof, `admin/vg-bytes` checks rind runs the bytes of the code it is about, and the cosimulation runs the VEX forms |
| the Rust call to rind's VAES AES-CBC decryption | `X86_64/AesCbcVaesFfi` | the call binding to the System V contract in `RindIsa/X86_64/AesCbcVaes.lean`. `admin/prove lean` checks the modeled bytes on Linux and `admin/apple-bytes` compares Apple's copy |
| Beneficial AI Foundation's Lean theorems of curve25519-dalek, in its X25519 and Edwards specs that `admin/import-dalek` vendors | `Armv7/Dalek` | published proofs; `admin/prove dalek` checks that every definition the restated functions reach in armv7's configuration is the text BAIF's proofs are about, but for one pinned pair that differs only in local names |
| rind's own HOL Light proofs of its assembly | `Armv7/AesHw`, `Armv7/AesNeon`, `Armv7/ChaCha20Cipher`, `Armv7/GhashNeon`, `Armv7/GhashV8`, `Armv7/Poly1305Asm`, `Armv7/Sha1Entry`, `Armv7/Sha256Entry`, `Armv7/Sha512Entry` | rind's proofs in `proofs/hol-light/`, checked against the bytes rind's build emits |
| rind's Lean proofs of its copies of BoringSSL's AVX2 and AVX-512 AES-GCM update kernels (x86_64) | `X86_64/VaesUpdate` | rind's proofs in `Rind/X86_64/AesGcmAvx2Update.lean` and `Rind/X86_64/AesGcmAvx512Update.lean`, checked against the bytes rind's build emits |
| rind's Lean proofs of the SHA-256 crypto-extension routine and the RSA 4x multiplication and 8x squaring routines | `Aarch64/Generated/Sha256Hw`, `X86_64/Generated/Mul4x`, `X86_64/Generated/Mulx4x`, `X86_64/Generated/Sqr8x`, `X86_64/Generated/Sqrx8x` | `admin/prove lean` derives the wrapper statements from the checked proofs, checks the wrappers' Rust, and checks the assembly against the bytes rind's build emits |
| rind's Lean proofs of its copy of aws-lc's NEON ChaCha20-Poly1305 seal and open (aarch64) | `Aarch64/ChaCha20Poly1305` | rind's proofs in `Rind/Aarch64/ChaCha20Poly1305Seal.lean` and `Rind/Aarch64/ChaCha20Poly1305Open.lean`, checked against the bytes rind's build emits |
| rind's combined HOL Light theorem for the aarch64 Montgomery product | `Aarch64/RsaMont` | `BN_MUL_MONT_SUBROUTINE_CORRECT` in `proofs/hol-light/aarch64/bn_mul_mont.ml`; `admin/prove hol-light aarch64` checks the Linux object code and `admin/apple-bytes` compares Apple's copy. Lean trusts the address bounds on both |

Hand models of Rust Aeneas cannot translate, each quoting the Rust it models:

- `Aarch64`: `AesGcmAead`, `AesGcmModel`, `ChaCha20NeonModel`, `FunsExternal`, `PointSelectModel`, `Sha256HwBinding`, `Sha256x4Model`, `SlhDsaGlue`, `TypesExternal`, `VgAesGcm`
- `Aarch64/MlKem`: `AssemblyExternal`
- `Argon2`: `FunsExternal`
- `Armv7`: `FunsExternal`
- `Mcu`: `Poly1305Model`, `Sha256IramModel`
- `Portable`: `Compare`
- `Rind`: `FrostSort`, `Hide`, `ReuseCache`, `RistrettoSelect`, `SumPasses`
- `X86_64`: `AeadDispatch`, `AesGcmModel`, `AesModesCpu`, `DigestAlgorithm`, `DigestDispatch`, `Dispatch`, `EcdsaDispatch`, `FunsExternal`, `GatherModel`, `GcmKey`, `HkdfExpand`, `HmacDispatch`, `KemModel`, `MlDsaApi`, `MlDsaPkcs8`, `MlKemRoutines`, `P256Dispatch`, `P384Dispatch`, `P521Dispatch`, `PointSelectModel`, `QuicDispatch`, `RsaDispatch`, `Sha256x8Model`, `SignatureBuffer`, `SlhDsaApi`, `SlhDsaGlue`, `SlhDsaShake`, `TypesExternal`, `VaesKeyModel`, `VgAesGcmModel`, `XWingModel`
- `X86_64/MlKem`: `AssemblyExternal`
- `Xmd`: `Model`
<!-- admin/ledger: end -->

The hand models [the hand-model quest](/quest/m2/verified/aeneas-fn-pointers.md)
retires stay until Aeneas translates the Rust they quote: the dispatch models,
`Dispatch`, `QuicDispatch`, `DigestDispatch`, `DigestAlgorithm`,
`HmacDispatch`, `AeadDispatch`, `RsaDispatch`, `EcdsaDispatch`,
`P256Dispatch`, and `P384Dispatch`, on function pointers and calls through `&dyn`
([AeneasVerif/aeneas#1500](https://github.com/AeneasVerif/aeneas/issues/1500));
`DigestAlgorithm`'s `Digest` also on `'static` borrows
([#727](https://github.com/AeneasVerif/aeneas/issues/727)); `HkdfExpand` on a
slice of borrowed slices
([#1186](https://github.com/AeneasVerif/aeneas/issues/1186));
`SignatureBuffer` on a closure that returns a borrow of its argument, which no
issue reports; `X86_64`'s `AesGcmModel`, `Portable`'s `Compare`, and `X86_64`'s
`FunsExternal`'s Keccak and ML-KEM sampler loads and stores, `zeroise`, and
Ed25519's AVX2 `v` and `lanes` on raw pointers, whose model is merged only
into a side branch
([#1428](https://github.com/AeneasVerif/aeneas/pull/1428)), `ptr::eq`,
`transmute`, and zipped iterators
([#1053](https://github.com/AeneasVerif/aeneas/issues/1053)); `X86_64/MlKem`'s
`AssemblyExternal`'s `MLKEM_REJ_UNIFORM_TABLE` and `Aarch64/MlKem`'s
`AssemblyExternal`'s `mlkem_rej_uniform_vartime` on its table, too long a
literal for Lean to elaborate; `ReuseCache` on atomics and `UnsafeCell`, and
the `Held` hypothesis on `Cell`, which Aeneas models as pure
([#1525](https://github.com/AeneasVerif/aeneas/issues/1525)); `SumPasses` on
iterator adapters and `FrostSort` on the standard library's sort, and
`Rind/Core.lean` (and `Rind/CoreLittleEndian.lean` for the native-endian
ones) on the other standard-library items, which Aeneas's library has no
model of. The ECDSA theorems' `Drbg` hypothesis is opaque by
`admin/prove`'s choice, not a limitation, and so are `X86_64/MlKem`'s
`AssemblyExternal`'s model of `mlkem_keygen_interleaves`, since the translation
leaves `crate::low` opaque, and `X86_64`'s `FunsExternal`'s of each
`Curve::oid`, which it takes from DER's
own translation.

## HOL Light proofs

`hol-light/<arch>/` holds rind's own [HOL Light](https://hol-light.github.io/)
proofs of the `asm!` blocks it runs, for routines whose published proofs do
not cover them, on [s2n-bignum](https://github.com/awslabs/s2n-bignum)'s
instruction models, tactics, and specs in rind's fork of it,
`thirdparty/s2n-bignum`, the revision rind's transliteration pins with rind's
changes, which [its `RIND.md`](/thirdparty/s2n-bignum/RIND.md) lists.
Each proof's object code is the block's bytes as rind's release build emits
them, which `admin/prove` extracts as `hol-light/objects.txt` lists, so no
transliteration is trusted: the proof lists the bytes and fails unless the
build's are the same. An axiom in
`Rind/<Arch>/` that restates one of these theorems names the file, whose
revision is rind's commit. `nix develop .#hol-light --command admin/prove
hol-light` checks them, and the s2n-bignum proofs the fork's `RIND.md` lists
as changed, in nixpkgs' HOL Light, each target's base loaded once and its
proofs in parallel, one per CPU. Each proof runs in a directory holding only
the files `objects.txt` says it reads. `admin/prove hol-light <arch>
<proof>...`, such as `admin/prove hol-light x86_64 ct_compare_16`, checks only
those proofs and the proofs that load them, and `admin/prove --fast hol-light
<arch>` skips each proof that passed under its current key before. A session,
below, holds every object file, so check a new read with `admin/prove
hol-light` too.

To develop one, `nix develop .#hol-light --command admin/prove session
<arch> [<file>]` starts a HOL Light session, on Linux, in which a proof
loads as `admin/prove hol-light` compiles it: s2n-bignum's `base.ml` for
`x86_64`, `aarch64`, or `armv7` (the AArch32 model's) loaded, on the same
load path, in the directory
holding the object code the proofs read. Given a file, such as
`proofs/hol-light/x86_64/ct_compare_16.ml`, it loads it and exits, failing if
any of it fails; otherwise it reads OCaml from stdin. Loading `base.ml`
takes minutes, so the first session on a set of inputs (HOL Light, DMTCP,
the kernel, and the fork's files) checkpoints it with DMTCP into an image of
about 400 MB in `~/.cache/rind/hol-light/`, which every later session on
those inputs, in any worktree, restores in under a second.

- `aarch64/bignum_eq.ml`: `BIGNUM_EQ_CORRECT`, s2n-bignum's proof of
  `bignum_eq` on the block in `low::aarch64::bignum_eq::bignum_eq`, which is
  s2n-bignum's routine without its `ret`.
- `x86_64/sha512_block_data_order_avx2.ml`:
  `SHA512_AVX2_SUBROUTINE_CORRECT`, rind's proof that the naked function
  `low::x86_64::sha512::sha512_block_data_order_avx2`, OpenSSL's routine for
  AVX2, computes s2n-bignum's FIPS 180-4 spec, `sha512_hash_blocks`, and
  stores it to the state, on s2n-bignum's x86 model with
  the instructions rind's fork adds (`thirdparty/s2n-bignum/RIND.md`). A
  naked function's object code is its whole section with its relocations and
  the read-only data they reach, here the round constants, which
  `admin/prove` extracts as an object file; the proof checks the constants
  against FIPS 180-4's. Its stack frame, which the routine aligns
  down to 2048 bytes, lies in the 3440 bytes below the stack pointer.
- `x86_64/sha256_block_data_order_avx2.ml`:
  `SHA256_AVX2_SUBROUTINE_CORRECT`, rind's proof that the naked function
  `low::x86_64::sha256::sha256_block_data_order_avx2`, OpenSSL's routine for
  AVX2, computes s2n-bignum's FIPS 180-4 spec, `sha256_hash_blocks`, and
  stores it to the state, as `sha512`'s above, on the same model; the proof
  checks its round constants against FIPS 180-4's. Its stack frame, which the routine aligns down to 1024
  bytes, lies in the 1648 bytes below the stack pointer.
- `x86_64/chacha20_ctr32_ssse3_4x.ml`:
  `CHACHA20_CTR32_SSSE3_4X_SUBROUTINE_CORRECT`, rind's proof that the naked
  function `low::x86_64::chacha20::chacha20_ctr32_ssse3_4x`, aws-lc's SSSE3
  ChaCha20, called in place on a nonempty buffer, as `cipher_ssse3_4x`
  calls it, leaves the buffer s2n-bignum's RFC 8439 spec,
  `chacha20_encrypt`, under the key, the 32-bit block counter, which wraps,
  and the nonce, on the same model. Its stack frame lies in the 320 bytes
  from 328 below the stack pointer, which needs the stack pointer plus 8 to be
  16-byte aligned at entry, as the ABI leaves it; its table, which `admin/prove` extracts
  with the code since the build places it in the function's own read-only
  section on Linux, must be 16-byte aligned. Its other premises, the buffer's
  disjointness from the code, table, and frame and its end at or below 2^64,
  are listed in `Rind/X86_64/ChaCha20Cipher.lean`'s module doc. It is of the
  `x86_64-unknown-linux-gnu` build's object, not musl's or Apple's:
  Apple's `aws_lc/ChaCha20_ctr32_ssse3_4x.apple.s` lacks the entry's
  `.align 32`, so its branches can land at other offsets, and its two tables
  are separate statics, not one section, so no proof covers it.
- `x86_64/aes_hw_ctr32_encrypt_blocks.ml` and `x86_64/aes_hw_cbc_encrypt.ml`:
  `AES_HW_CTR32_ENCRYPT_BLOCKS_SUBROUTINE_CORRECT`,
  `AES_HW_CBC_ENCRYPT_ENCRYPT_SUBROUTINE_CORRECT`, and
  `AES_HW_CBC_ENCRYPT_DECRYPT_SUBROUTINE_CORRECT`, rind's proofs that the
  naked functions `low::x86_64::aes_ctr::aes_hw_ctr32_encrypt_blocks` and
  `low::x86_64::aes_cbc::aes_hw_cbc_encrypt`, aws-lc's AES-NI routines,
  called in place as `hw_ctr32`, `hw_encrypt`, and `hw_decrypt` call them,
  leave each block of the buffer its CTR32 or CBC result in
  `x86_64/aes_hw_spec.ml`, under an `AES_KEY` of 9, 11, or 13 rounds, on the
  same model; `x86_64/aes_hw_lib.ml` holds what the two proofs share. CTR's
  stack frame lies in the 160 bytes below the stack pointer and CBC's in the
  48. The routines start their own Mach-O sections, aligned to 32 bytes for
  CTR and 16 for CBC. `admin/apple-bytes` checks them against the Linux
  objects that `Rind/X86_64/AesModesLow.lean`'s theorems cover.
- `aarch64/bn_mul_mont.ml`: `BN_MUL_MONT_SUBROUTINE_CORRECT`, rind's
  proof that the naked function `low::aarch64::mont::bn_mul_mont`, aws-lc's
  Montgomery multiplication, writes the Montgomery product
  `x * y / 2^(64k) mod m` of its `k`-word operands, as s2n-bignum's
  `bignum_montmul` states it, given `-m^-1 mod 2^64` and
  `x * y <= 2^(64k) * m`, for every width from two words up: for `k < 2^58`,
  a 16-aligned stack pointer, and `z` and the `16k + 128` bytes below the
  stack pointer disjoint from the code, the inputs, and each other, so `z`
  may not alias `x`. Apple's copy starts its own 32-byte aligned Mach-O
  section. `admin/apple-bytes` checks that its bytes match the proven Linux
  object. At a multiple of four it also needs `x + 32` and `m + 32` not to wrap
  past `2^64`, since the 4x path reads the carry of adding 32 to those
  pointers. On arm64 macOS, [XNU sets the maximum user address](https://github.com/apple-oss-distributions/xnu/blob/f6217f891ac0bb64f3d375211650a4c1ff8ca1ea/osfmk/mach/arm/vm_param.h#L129-L139)
  to `0x00007ffffe000000`, leaving room even with a tagged top byte.
  The theorem covers the dispatch, the stack frame, and the
  callee-saved registers the function restores. It joins one theorem for
  each routine the dispatch reaches, each with that routine's own frame:
  `BN_MUL_MONT_GENERIC_SUBROUTINE_CORRECT` for a width that is not a multiple
  of four, which the width-generic path runs in up to `8k + 72` bytes;
  `BN_MUL_MONT_MUL4X_SUBROUTINE_CORRECT` for a multiple of four, through
  `__bn_mul4x_mont` in `8k + 160` bytes, except a multiple of eight with
  `x = y`; and `BN_MUL_MONT_SQR8X_SUBROUTINE_CORRECT` for that case, the
  squarings `__bn_sqr8x_mont` runs in `16k + 128` bytes.
  `Rind/Aarch64/RsaMont.lean` restates the joined theorem as an axiom on the
  wrapper `low::aarch64::mont::mul_mont` and proves rind's `mont_mul` and
  `mont_sqr` return their products for inputs in `MontArgs`.
  The function has no relocations.
- `x86_64/bn_mul_mont_nohw.ml`: `BN_MUL_MONT_NOHW_SUBROUTINE_CORRECT`, rind's
  proof that the naked function `low::x86_64::mont::bn_mul_mont_nohw`,
  aws-lc's word-serial Montgomery multiplication, writes the Montgomery
  product `x * y / 2^(64k) mod m` of its `k`-word operands, from two words up,
  as s2n-bignum's `bignum_montmul` states it, given `-m^-1 mod 2^64` and
  `x * y <= 2^(64k) * m`. The theorem covers the whole function: its stack
  frame of up to `8k + 1088` bytes below the stack pointer, aligned and probed
  a page at a time, and the callee-saved registers it restores. The function
  has no relocations, so its object is its section alone.
  `Rind/X86_64/RsaMont.lean` derives `nohw_spec` from the generated axiom for the
  Rust wrapper `low::x86_64::mont::nohw`, for widths below `2^32`, which the
  routine's `mov r9d, r9d` needs. `admin/apple-bytes` checks Apple's copy
  against the proven Linux object.
- `x86_64/sha256_compress_blocks_shaext.ml` and
  `x86_64/sha256_finish_shaext.ml`: `SHA256_COMPRESS_BLOCKS_SHAEXT_CORRECT`
  and `SHA256_FINISH_SHAEXT_CORRECT`, rind's proofs that the blocks in
  `low::x86_64::sha256::sha256_compress_blocks_shaext` and
  `sha256_finish_shaext`, its routines for the SHA extensions, compute
  s2n-bignum's FIPS 180-4 spec, `sha256_hash_blocks`. The first stores it to
  the state over its blocks, any number of them. The second leaves the
  digest's bytes in xmm2 and xmm1, over its blocks and then the padded block,
  or two, that it builds from the tail's whole 16-byte lanes in memory, the
  lane where the message ends as r10 and r11, and the length's word in r8.
  Both run one round body, which `x86_64/sha256_shaext_rounds.ml` proves
  once, `SHA256_SHAEXT_ROUNDS_CORRECT`. They read the round constants and
  the byte-swap mask through rcx from the static `low::x86_64::sha256::K`,
  whose bytes `admin/prove` extracts and the proof checks against FIPS
  180-4's. `Rind/X86_64/Sha256Shaext.lean` derives both wrapper contracts and
  proves that the finish's padding, plain Rust above its block, builds the
  block, or two, that FIPS 180-4 pads.
- `<arch>/ct_compare_16.ml` and `<arch>/ct_compare_bytes.ml`, on x86_64,
  aarch64, and armv7: `CT_COMPARE_16_CORRECT` and `CT_COMPARE_BYTES_CORRECT`,
  that the blocks in `low::<arch>::cpu::ct_compare_16` and `ct_compare_bytes`,
  `low::arm::cpu` on armv7, return zero exactly when their inputs are equal,
  and `CT_COMPARE_16_SAFE` and `CT_COMPARE_BYTES_SAFE`, in s2n-bignum's style,
  that their trace of loads and branches is a function of the addresses and
  length alone, each load in bounds. On x86_64 and aarch64 both functions
  are `#[inline(never)]` with fixed registers, so the proof covers their
  one copy. On armv7 they are A32 routines in a `global_asm!`, which
  `admin/prove` finds by their symbols without rind's version, and the
  theorems, on the fork's AArch32 model below, cover each from entry to
  return for a caller in A32 or T32, so every armv7 target, the Thumb-2
  Rust of `armv7-linux-androideabi` and the `thumbv7` targets included,
  runs the code they are about. `ct_compare_bytes` saves R4 and LR in the
  8 bytes below SP, which its theorems assume aligned, below 2^32, and
  apart from the code and, for `CT_COMPARE_BYTES_CORRECT`, the strings.
- `x86_64/p256_montjmixadd.ml`, `x86_64/p256_montjmixadd_alt.ml`, and
  `aarch64/p256_montjmixadd.ml`: `P256_MONTJMIXADD_SAME_X_SUBROUTINE_CORRECT`
  and `P256_MONTJMIXADD_ALT_SAME_X_SUBROUTINE_CORRECT`, rind's proofs that the
  blocks in `low::x86_64::p256_montjmixadd::p256_montjmixadd`,
  `low::x86_64::p256_montjmixadd_alt::p256_montjmixadd_alt`, and
  `low::aarch64::p256_montjmixadd::p256_montjmixadd`, which is s2n-bignum's
  `p256_montjmixadd_alt`, leave the sum's z zero when the two points are
  equal, which s2n-bignum's correctness theorem excludes, or opposite, whose
  sum it states only as the point at infinity. Each
  file carries s2n-bignum's definitions and lemmas for its routine and
  replays its simulation: the routine's z is z1 times x2 z1² - x1, zero mod p
  when the points' x's agree. `p256_montjmixadd_spec` in
  `Rind/<Arch>/S2nBignum.lean` restates it with s2n-bignum's theorem for
  unequal points, so P-256 verification adds first and compares y's only
  when z is zero.
- `x86_64/p384_montjmixadd.ml`, `x86_64/p384_montjmixadd_alt.ml`, and
  `aarch64/p384_montjmixadd.ml`: `P384_MONTJMIXADD_SAME_X_SUBROUTINE_CORRECT`
  and `P384_MONTJMIXADD_ALT_SAME_X_SUBROUTINE_CORRECT`, the same for P-384's
  blocks in `low::x86_64::p384_montjmixadd::p384_montjmixadd`,
  `low::x86_64::p384_montjmixadd_alt::p384_montjmixadd_alt`, and
  `low::aarch64::p384_montjmixadd::p384_montjmixadd`, which is s2n-bignum's
  `p384_montjmixadd_alt`, which `p384_montjmixadd_spec` in
  `Rind/<Arch>/S2nBignum.lean` restates.
- `<arch>/mldsa_pointwise_acc_l4.ml`, `<arch>/mldsa_pointwise_acc_l5.ml`, and
  `<arch>/mldsa_pointwise_acc_l7.ml`, on x86_64 and aarch64:
  `MLDSA_POINTWISE_ACC_L4_CORRECT`, `MLDSA_POINTWISE_ACC_L5_CORRECT`, and
  `MLDSA_POINTWISE_ACC_L7_CORRECT`, s2n-bignum's proofs that the blocks in
  `low::<arch>::mldsa_pointwise_acc_l4`, `l5`, and `l7`, its AVX2 and NEON
  ML-DSA routines, write each coefficient of their 4, 5, or 7 rows' summed
  pointwise products times `2^-32` mod `q`, within `q - 1` in magnitude,
  when the first input's coefficients are within `q - 1` and the second's
  within `9q - 1`. They drop upstream's hypothesis
  that the two inputs do not overlap: the Rust wrappers borrow both as
  shared references, which may alias, and the routines only read them. Each
  theorem ends where its block does, on aarch64 before the RET the block
  lacks, and on x86_64, where it starts at the block's ENDBR64, after the
  VZEROUPPER in the RET's place. The x86_64 ones also assume each pointer
  32-byte aligned and the constant table s2n-bignum's. Their wrappers pass
  the static `low::x86_64::mldsa::qdata::QDATA`, whose first 64 bytes, the
  ones the blocks read, `admin/prove` extracts;
  `x86_64/mldsa_pointwise_acc_qdata.ml` checks them against s2n-bignum's
  table and proves, `MLDSA_POINTWISE_ACC_QDATA`, that they meet the
  theorems' hypothesis on it. Each proof steps through one iteration of its
  block's loop, `MLDSA_POINTWISE_ACC_L4_BODY` and so on, and carries it
  around the loop's 16 by an invariant; `common/mldsa_pointwise_acc.ml` and
  `<arch>/mldsa_pointwise_acc_lib.ml` hold what the six share.
  `Rind/<Arch>/MlDsaRoutines.lean` restates them.
- `x86_64/mldsa_pointwise.ml`: `MLDSA_POINTWISE_CORRECT`, s2n-bignum's
  proof that the block in `low::x86_64::mldsa_pointwise::mldsa_pointwise`
  writes each coefficient of its inputs' pointwise product times `2^-32`
  mod `q`, within `q - 1` in magnitude, when both inputs' coefficients are
  within `9q - 1`, without upstream's hypothesis that the two inputs do not
  overlap, from the block's ENDBR64 through the VZEROUPPER in its RET's
  place, as for the multiply-accumulates. It assumes each pointer 32-byte
  aligned and the constant table s2n-bignum's, which its wrapper passes as
  the static `low::x86_64::mldsa::POINTWISE_QDATA`; the file checks its
  bytes, which `admin/prove` extracts, and proves, `MLDSA_POINTWISE_QDATA`,
  that they meet the hypothesis. `Rind/X86_64/MlDsaRoutines.lean` restates
  it.
- `armv7/gcm_init_neon.ml` and `armv7/gcm_ghash_neon.ml`:
  `GCM_INIT_NEON_SUBROUTINE_CORRECT` and
  `GCM_GHASH_NEON_SUBROUTINE_CORRECT`, rind's proofs that aws-lc's NEON
  GHASH in `low::arm::ghash_armv4`, which armv7 runs without the crypto
  extension, computes SP 800-38D's GHASH. `gcm_init_neon` stores the key H
  twisted, H times x modulo POLYVAL's polynomial x^128 + x^127 + x^126 +
  x^121 + 1, as s2n-bignum's `ghash_twist` states it, and `gcm_ghash_neon`
  leaves in Xi `nist_ghash`, the fork's SP 800-38D spec, of its blocks
  under H from Xi, for one block up. Its loop builds each 64x64 carry-less
  product from eight `vmull.p8` byte products; `PMUL_P8_CONV` proves each
  of the three a Karatsuba step needs, and the shift reduction after them
  is Gueron's Proposition 3, `polyval_reduce_prop3`, as one bit-blasted
  identity, so each block is s2n-bignum's `polyval_dot` with the twisted
  key, which its `NIST_GHASH_IS_POLYVAL` relates to `nist_ghash`. Both are
  A32 routines in a `global_asm!` that `admin/prove` finds by their
  symbols, and the theorems cover each from entry to return for a caller in
  A32 or T32, so every armv7 target. `GCM_INIT_NEON_SAFE` and
  `GCM_GHASH_NEON_SAFE` prove that each one's branch and memory-access trace
  depends only on its addresses, block count, and return address, and every
  access stays within H, the table, Xi, or the input.
  `Rind/Armv7/GhashNeon.lean` restates the functional theorems about
  `NeonTable::new` and `NeonTable::ghash`, and `Rind/Armv7/AesGcm.lean`'s
  `neon_new_ghashFor` proves the table `new` builds hashes as `GhashFor`
  asks, which `Parts::tagged`'s proof takes.
- `armv7/poly1305_arm.ml`: `OPENSSL_POLY1305_NEON2_ADDMULMOD_SAFE` proves
  that the two-lane add-multiply routine's branches and memory accesses
  depend only on its four pointers, entry point, and return address. It
  reads the first 40 bytes of each input and writes the first 40 bytes of
  the output, including when the output aliases the accumulator.
  `OPENSSL_POLY1305_NEON2_ADDMULMOD_CORRECT` proves that the stored
  digits in both lanes equal `poly1305_addmul26`. When the limbs of
  `x + c` fit in 28 bits and those of `y` in 27, `POLY1305_ADDMUL26`
  bounds the result limbs to 27 bits and gives the field value
  `(x + c) * y mod (2^130 - 5)` in each lane.
  `OPENSSL_POLY1305_NEON2_BLOCKS_SAFE` proves the trace through return for
  every 32-bit length, including zero. Branches and addresses depend only
  on the arguments, stack pointer and return address. Reads stay within the
  input, accumulator, key table and stack frame. The routine returns zero
  for empty input and `(len - 1) % 32 + 1` otherwise.
  `OPENSSL_POLY1305_NEON2_BLOCKS_CORRECT` proves both stored lanes through
  return for the same lengths. Each 64-byte iteration computes
  `h*r⁴ + m₀*r² + m₁` per lane, and the optional 32-byte iteration computes
  `h*r² + m`, including the high bit of each full block. `POLY1305_RUN_FIELD`
  proves these equations modulo the prime. With 28-bit accumulator limbs
  and 27-bit table limbs, consuming a pair leaves all limbs below 2²⁷.
  The blocks routine restores SP and the callee-saved NEON registers Q4–Q7.
  A call that consumes zero pairs preserves the incoming accumulator.
  In Lean, `Rind/Armv7/Poly1305Mac.lean`'s `mac_spec` proves that the
  Aeneas translation of the Rust constructor, any sequence of `add_bytes`
  calls, and `finish` returns RFC 8439's tag. The invariant keeps the
  unconsumed suffix and both accumulators' outstanding powers of the key.
  The proof covers the empty message, partial blocks, and updates spanning
  multiple one-MiB assembly calls, the translated one-MiB cap and
  consumed-byte subtraction in `blocks` included. `Rind/Armv7/Axioms.lean`
  checks its dependencies on the squaring, in-place add-multiply and
  `neon2_blocks` contracts, which state only the assembly calls.
- `armv7/sha1_armv4.ml` proves that each of aws-lc's three routines,
  `sha1_block_data_order_hw`, `_neon`, and `_nohw`, stores the FIPS 180-4
  compression of one or more blocks from an arbitrary chaining state.
  `SHA1_BLOCK_DATA_ORDER_HW_SUBROUTINE_CORRECT` covers the crypto
  extension's routine from entry through return to an A32 or T32 caller,
  including its 64-byte stack frame.
  `SHA1_BLOCK_DATA_ORDER_NEON_SUBROUTINE_CORRECT` and
  `SHA1_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_CORRECT` cover the NEON and
  integer routines from entry through return, over the message as one
  memory region, with the 120 and 360 bytes below the stack pointer that
  their frames use. The NEON routine aligns its frame down to 16 bytes, so
  its proof names the frame by an offset of at most 16 from the region's
  base. Its last block reloads that block's words, which the proof steps
  through. For each routine a `_TRACE` theorem also proves that the code,
  state and message addresses, block count, incoming stack pointer and
  return address determine its trace through return. The NEON routine's
  `ldrne r9, [sp]` is conditional: after the last block, SP is already
  restored and the load is skipped. So
  `SHA1_BLOCK_DATA_ORDER_NEON_SUBROUTINE_SAFE` also bounds that routine's
  trace with `memaccess_inbounds`: every load stays inside the 120 bytes
  below the stack pointer, the state, the message, or the four round
  constants, and every store inside the stack region or the state. The other
  two routines' traces carry no such bound. The shared
  specification, `sha1_spec.ml`, checks the padded `abc` block against its
  known digest. The proof reads the four round constants from the same
  release object as the instruction bytes.
  `Rind/Armv7/Sha1Entry.lean` restates the three about `sha1_compress_hw`,
  `sha1_compress_neon`, and `sha1_compress_nohw`, over `Rind/HolSha1.lean`'s
  transliteration of `sha1_spec.ml`, and proves that the Rust block
  dispatch computes the FIPS 180-4 block function on every armv7 CPU,
  including its empty-input return. As for SHA-256 below,
  `Rind/Armv7/ShaBlocks.lean` composes it with the padded tail, the
  generated `Rind/Armv7/Sha.lean` proves the SHA-1 `Hash` impl, and
  `Rind/Armv7/DigestApi.lean`'s `sha1_context` covers the `SHA1` static
  through `Context::new`, `update`, `finish`, and `Digest::as_ref`.
- `armv7/sha256_armv4.ml`: `SHA256_BLOCK_DATA_ORDER_HW_SUBROUTINE_CORRECT`,
  rind's proof that aws-lc's `sha256_block_data_order_hw` in
  `low::arm::sha_armv4`, which armv7 runs where the CPU has the crypto
  extension, stores to the state s2n-bignum's FIPS 180-4 spec,
  `sha256_hash_blocks`, of its blocks from the state, for one block up.
  Stepping keeps each Q register a `sha256_quad` of the spec's words, so
  each `sha256h` and `sha256h2` pair is four of the spec's rounds,
  `SHA256H_STEP`, and each `sha256su0` and `sha256su1` pair four words of
  its message schedule. The routine reaches K256 through an offset in a
  literal word before it, so `admin/prove` extracts the code from K256
  through the routine's end, `K256..sha256_block_data_order_hw`, with
  `sha256_block_data_order_nohw` and `_neon` between, and the proof reads
  K256's words and the literal from that code. The theorem covers the
  routine from entry to return for a caller in A32 or T32, so every armv7
  target. `SHA256_BLOCK_DATA_ORDER_HW_CORE_TRACE` gives the crypto-extension
  routine's exact sequence of loads, stores, and jumps from entry through
  the state store for any positive block count the routine accepts.
  `SHA256_BLOCK_DATA_ORDER_HW_SUBROUTINE_TRACE` adds the final jump to
  the caller's return address. `SHA256_BLOCK_DATA_ORDER_NEON_SUBROUTINE_CORRECT` and
  `SHA256_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_CORRECT` prove the same of the
  NEON and integer routines, which armv7 runs without the crypto extension,
  over the message as one region of memory. Stepping names each state word
  by the spec's round that computes it, `SHA256_NOHW_ROUNDS` and
  `SHA256_NEON_ROUNDS`, and the NEON routine's Q registers as quads of
  schedule words; each loop runs its 48 scheduling rounds unrolled.
  The corresponding `_SUBROUTINE_TRACE` theorems obtain each block's
  observations in that same execution. They compose the blocks with the
  loop branches, the prologue and the pop that reads the saved registers
  and jumps to the caller. For all three routines the public inputs are
  the code, state and message addresses, block count, incoming stack
  pointer and caller's return address. Two calls to the same routine
  agreeing on these inputs emit identical traces, including the aligned
  NEON frame accesses, the pop's stack read and the final jump destination.
  The integer and NEON routines' traces hold conditional accesses: the
  integer routine's `ldreq r3, [sp, #0x40]`, and the NEON routine's
  `strne r1, [sp, #0x44]`, `ldrne r2, [sp]` and `ldreq sp, [sp, #0x4c]`,
  each recorded with length zero when skipped. So
  `SHA256_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_SAFE` and
  `SHA256_BLOCK_DATA_ORDER_NEON_SUBROUTINE_SAFE` bound those traces with
  `memaccess_inbounds`: every load stays inside the 112 or 136 bytes below
  the stack pointer, the state, the message, K256 with its terminator, or
  the NEON routine's literal, and every store inside the stack region or
  the state. The crypto extension routine has no conditional access, and
  its trace carries no such bound.
  `Rind/Armv7/Sha256Entry.lean` restates the three about
  `sha256_compress_hw`, `sha256_compress_neon`, and `sha256_compress_nohw`,
  and proves that the Rust block dispatch computes the FIPS 180-4 block
  function on every armv7 CPU, including its empty-input return.
  `Rind/Armv7/ShaBlocks.lean` composes the dispatch with the padded tail.
  The generated `Rind/Armv7/Sha.lean` then proves the SHA-256 `Hash` impl,
  including streaming updates and finalization. Each call's slice fits the
  32-bit address space, while the accumulated byte count can exceed it.
  `Rind/Armv7/DigestApi.lean` composes that proof through the public digest
  dispatch. `sha256_context` covers the `SHA256` static, `Context::new`, any
  partition of a message into `update` calls, and the bytes `finish` returns
  through `Digest::as_ref`. It also shows `finish` resets the context for
  reuse. `admin/prove` derives its dispatch model from the x86_64 model whose
  Rust quotes it checks. `Rind/Armv7/Axioms.lean` checks the new theorems use
  only the existing SHA-256 assembly restatements beyond Lean's axioms.
  HMAC over SHA-1 and SHA-256 composes both `Hash` impls' proofs: the
  generated `Rind/Armv7/Hmac.lean`, `HmacDispatch.lean`, and `HmacApi.lean`
  are x86_64's with the target renamed and with only the SHA-1 and SHA-256
  statics, keys, and computations, as armv7's translation reaches no
  SHA-384 or SHA-512 `Hash` impl. They cover `Key::new` with keys of any
  length, `sign`, `verify`, `Context`'s updates and signing, and cloning the
  streaming state under a `Context` on every armv7 CPU, and
  `Rind/Armv7/Axioms.lean` checks they rest only on the SHA-1 and SHA-256
  restatements above and, for `verify`, the constant-time compares'.
- `armv7/sha512_armv4.ml`: `SHA512_BLOCK_DATA_ORDER_NEON_SUBROUTINE_CORRECT`,
  rind's proof that aws-lc's `sha512_block_data_order_neon` in
  `low::arm::sha_armv4`, which armv7 runs where the CPU has NEON, stores to
  the state s2n-bignum's FIPS 180-4 spec, `sha512_hash_blocks`, of its
  blocks from the state, for one block up. Its first 16 rounds are
  straight-line D-register code and its other 64 a loop of four 16-round
  passes on a constant counter, which stepping unrolls, so stepping a
  block's 2,897 instructions keeps each Q register a join of two of the
  spec's words:
  each state word is the round's `a` or `e` it was, the round's sums fold
  into the next round's, and the schedule's vector operations, split into
  their lanes, fold into `sha512_msg_schedule`. The routine reaches K512
  through an `adr` back to it, so `admin/prove` extracts the code from
  K512 through the routine's end, `K512..sha512_block_data_order_neon`,
  with `sha512_block_data_order_nohw` between. The theorem covers the
  routine from entry to return for a caller in A32 or T32, so every armv7
  target, and `Rind/Armv7/Sha512Entry.lean` restates it about
  `compress_neon`. For the integer routine,
  `SHA512_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_CORRECT` proves the same result
  for `compress_nohw`. A round invariant tracks the eight working words and
  the last sixteen schedule words as SP moves down eight bytes per round.
  The block proof composes all 80 rounds with feed-forward. The outer loop
  advances by 128 bytes per block and restores the caller's registers from
  the 752-byte frame. `SHA512_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_SAFE`, in
  s2n-bignum's style, proves its trace of loads, stores, and branches from
  entry to return a function of the code's address, the three arguments,
  SP, and the return address alone, each access in K512, the blocks, the
  state, or the 752 bytes below SP, and each store in the last two. Each
  round's trace is proven once per body and branch and chained 80 times;
  the low byte of K512's word that ends each loop decides only a
  predicated `orr`, whose value the proof takes from K512's bytes.
- `armv7/vpaes_encrypt.ml`: `VPAES_ENCRYPT_FIPS197_SUBROUTINE_CORRECT`,
  rind's proof that aws-lc's `vpaes_encrypt` in `low::arm::vpaes_armv7`,
  which armv7 runs for an AES block without the crypto extension, stores
  FIPS 197's cipher of its block, as the fork's `common/fips197.ml` states
  its rounds, under AES-128, AES-192, or AES-256 round keys in the form
  `vpaes_schedule` gives them: the first through vpaes's input transform,
  the middle ones mixed, transformed, and xored with 0x5b, and the last
  xored with 0x63, each permuted as ShiftRows has left that round's state.
  It rests on `VPAES_ENCRYPT_SUBROUTINE_CORRECT`, that the routine computes
  `vpaes_cipher`, vpaes's rounds of `vtbl` lookups as the code runs them,
  and `VPAES_CIPHER`, that those rounds are FIPS 197's on a state whose
  bytes pass through vpaes's GF(2)-linear transform, permuted as ShiftRows
  has left them; each round's lanes are a bit-blasted identity over the
  S-box outputs, once the 256 bytes check the S-box tables. Stepping keeps
  each `vtbl` lane folded until its index is known and names each round's
  intermediate values. `admin/prove` extracts the code from
  `_vpaes_consts` through the routine's end, resolving its two calls to
  `_vpaes_preheat` and `_vpaes_encrypt_core` as the linker does. The
  theorem covers the routine from entry to return for a caller in A32 or
  T32, so every armv7 target. `VPAES_ENCRYPT_SAFE` proves that its branch
  and memory-access trace depends only on the round count and addresses.
- `armv7/vpaes_ctr32.ml`: `VPAES_CTR32_FIPS197_SUBROUTINE_CORRECT`, rind's
  proof that aws-lc's `vpaes_ctr32_encrypt_blocks` in
  `low::arm::vpaes_armv7`, which armv7 runs for the CTR32 blocks bsaes
  leaves, called in place as rind calls it, xors each block with FIPS 197's
  cipher of its counter block, `aes_ctr32_block` of `armv7/aes_ctr32_spec.ml`,
  under round keys in `vpaes_schedule` form. Each block goes through
  `_vpaes_encrypt_core`, whose own theorem, `VPAES_ENCRYPT_CORE_CORRECT` in
  `armv7/vpaes_encrypt.ml`, the loop applies whole; `vpaes_encrypt` applies
  it too. `admin/prove` extracts the code from `_vpaes_consts` through the
  routine's end, whose first 0x320 bytes are `vpaes_encrypt.ml`'s.
  `VPAES_CTR32_ENCRYPT_BLOCKS_SAFE` proves a secret-independent trace
  for every supported block count, including zero.
- The `VPAES_SET_ENCRYPT_KEY_{128,192,256}_SUBROUTINE_CORRECT` theorems in
  `armv7/vpaes_set_encrypt_key.ml` prove that key setup returns zero and
  stores the round count and all 11, 13 or 15 FIPS 197 round keys in
  `vpaes_schedule` form. The AES-192 expansion in `common/fips197_192.ml`
  is checked against all 52 words in FIPS 197 Appendix A.2.
  `VPAES_SET_ENCRYPT_KEY_SAFE` proves that the key length and public
  addresses determine the trace and all memory accesses stay in bounds.
- `VPAES_ENCRYPT_KEY_TO_BSAES_FIPS197_SUBROUTINE_CORRECT` in
  `armv7/vpaes_encrypt_key_to_bsaes.ml` proves that the conversion
  `NeonKey::new` runs once at setup turns round keys in `vpaes_schedule`
  form into `bsaes_schedule` form and stores the round count plus one.
  `bsaes_schedule` and `bsaes_round_key`, in `armv7/bsaes_schedule.ml`,
  are the plain layout `_bsaes_key_convert` reads and the bsaes proofs
  take. `VPAES_ENCRYPT_KEY_TO_BSAES_SUBROUTINE_CORRECT`
  states the same for any source keys, and
  `VPAES_ENCRYPT_KEY_TO_BSAES_SAFE` proves that the round count and
  public addresses determine the trace and all memory accesses stay in
  bounds.
- `BSAES_CTR32_SUBROUTINE_CORRECT` in `armv7/bsaes_ctr32.ml` proves that
  aws-lc's `bsaes_ctr32_encrypt_blocks` xors each block in place with FIPS
  197's cipher of its `aes_ctr32_block` counter, from eight blocks on,
  with round keys in `bsaes_schedule` form for AES-128, AES-192, or AES-256.
  The routine converts the keys into its stack frame, encrypts batches of
  eight counter blocks, and writes only the remaining blocks in a short
  tail. The ABI proof covers entry through return and restores the
  caller's saved registers. `BSAES_CTR32_ENCRYPT_BLOCKS_SAFE` proves that
  the whole call's branch and memory-access trace depends only on the
  public addresses, block count, and round count, and every access stays
  within the declared regions.
- `BSAES_ENCRYPT8_CORE_CORRECT` in `armv7/bsaes_ctr32.ml` proves that aws-lc's
  `_bsaes_encrypt8_alt`, the bitsliced cipher `bsaes_ctr32_encrypt_blocks`
  in `low::arm::vpaes_armv7` runs on each eight counter blocks, returns
  FIPS 197's cipher of each block, `aes_fips_cipher` of
  `armv7/aes_cipher_spec.ml` (which `vpaes_encrypt.ml` states its rounds in
  too), from its entry to its return, given the blocks and round key 0 in
  `bsaes_round_key` form, the middle round keys bitsliced as
  `_bsaes_key_convert` stores them, and after them the last round key in
  memory order, xored with 0x63 as `bsaes_ctr32_encrypt_blocks` stores it;
  the keys carry the S-box's xor with 0x63. Each block of the code is a theorem of its own: the S-box circuit's
  outputs are checked against FIPS 197's S-box by a 256-entry truth table
  per output bit, the bitslice, MixColumns, key xors, and unbitslice bit by
  bit, and each round's byte orders against FIPS 197's rounds lane by lane.
  `admin/prove` extracts the code from `_bsaes_decrypt8` through
  `bsaes_ctr32_encrypt_blocks`, since `bsaes_cbc_encrypt` between them
  calls `_bsaes_decrypt8`. `BSAES_KEY_CONVERT_CORRECT` proves the
  conversion from `bsaes_schedule` to that frame.
- `Rind/Armv7/AesNeon.lean` restates the FIPS 197 theorems of the five routines above about
  `NeonKey::new`, `encrypt_block`, and the opaque wrappers `ctr32_bsaes` and
  `ctr32_vpaes`, over its transliterations of `aes_fips_cipher`,
  `aes192_key_expansion`, and `bsaes_schedule`, leaving `vpaes_schedule`
  opaque, since it only links key setup to the ciphers. It proves the
  cipher and the key schedules Vale's, and `Rind/Armv7/AesGcm.lean` that the
  translated `NeonKey::ctr32`, bsaes over the run `bsaes_blocks` picks and
  vpaes from the counter `add32` steps past it, XORs in GCTR's keystream.
- `armv7/x25519_neon.ml`: `X25519_NEON_SUBROUTINE_CORRECT`, rind's proof
  that BoringSSL's `x25519_NEON` in `low::arm::curve25519`, SUPERCOP's
  `neon2` Montgomery ladder, which armv7 runs for X25519's shared secret
  where the CPU has NEON, writes HOL Light's `rfcx25519` of the scalar and
  the point. It goes block by block: stepping names each 64-bit lane of the
  Q registers, and a lift follows the names back to the block's inputs,
  giving each lane's signed value as an integer expression with numeral
  bounds that rule out overflow, and checks the block's outputs congruent
  mod 2^255 - 19 to its result. Between blocks a field element is ten
  signed 32-bit limbs at radix 2^25.5, each within a bound every
  multiplication's input meets and its output keeps. The ladder's 255 bits
  are one theorem over the ladder's invariant, the inversion's addition
  chain its 12 rounds, and the routine's theorem composes them, the
  scalar's clamping, the point's unpacking, and the final freeze as big
  steps. The routine aligns its frame down to 32, so the theorem takes the
  832 bytes below sp, of which it uses at most 828. It covers the routine
  from entry to return for a caller in A32 or T32, so every armv7 target,
  and `Rind/Armv7/Curve25519.lean` derives `ladder_neon`'s statement from
  the axiom generated from it.
  `X25519_NEON_SUBROUTINE_SAFE` proves that the three buffer addresses,
  code location, caller's SP, and return address determine the branch
  and memory-access trace. The routine reads only the scalar, point,
  and frame, and writes only the output and frame.
- `armv7/aes_hw_set_key.ml`, `armv7/aes_hw_encrypt.ml`,
  `armv7/aes_hw_ctr32_encrypt_blocks.ml`, `armv7/gcm_init_v8.ml`, and
  `armv7/gcm_ghash_v8.ml`: rind's proofs that aws-lc's `aesv8-armx` and
  `ghashv8-armx` routines in `low::arm::aesv8_armx` and
  `low::arm::ghashv8_armx`, which armv7 runs where the CPU has the crypto
  extension, write FIPS 197's round keys
  (`AES_HW_SET_ENCRYPT_KEY_SUBROUTINE_CORRECT`), encrypt a block under them
  (`AES_HW_ENCRYPT_SUBROUTINE_CORRECT`), XOR CTR's keystream into blocks in
  place (`AES_HW_CTR32_ENCRYPT_BLOCKS_SUBROUTINE_CORRECT`), store the first
  two powers of the twisted GHASH key (`GCM_INIT_V8_SUBROUTINE_CORRECT`),
  and fold blocks into GHASH's state as `nist_ghash` does
  (`GCM_GHASH_V8_SUBROUTINE_CORRECT`), over `armv7/aesv8_spec.ml` and
  `armv7/aes_ctr32_spec.ml`. `Rind/Armv7/AesHw.lean` and
  `Rind/Armv7/GhashV8.lean` restate them about the Rust wrappers, and
  `AesHw.lean` proves the cipher and key schedule they state Vale's.
  `AES_HW_SET_DECRYPT_KEY_SUBROUTINE_CORRECT` in `armv7/aes_hw_set_key.ml`,
  `armv7/aes_hw_decrypt.ml`, and `armv7/aes_hw_cbc_encrypt.ml` prove the
  decryption key schedule, block decryption, and CBC, encryption over the
  cipher above and decryption over `armv7/aesv8_spec.ml`'s AESD and AESIMC
  rounds. `AesHw.lean` restates those contracts and proves the decryption
  schedule and rounds equal FIPS 197's equivalent inverse cipher. CBC's
  next-IV writeback updates a local copy that the wrapper discards.
  `AES_HW_SET_ENCRYPT_KEY_SAFE`,
  `AES_HW_SET_DECRYPT_KEY_SAFE`, `AES_HW_ENCRYPT_SAFE`, `AES_HW_DECRYPT_SAFE`,
  `AES_HW_CTR32_ENCRYPT_BLOCKS_SAFE`, `AES_HW_CBC_ENCRYPT_SAFE`,
  `GCM_INIT_V8_SAFE`, and `GCM_GHASH_V8_SAFE` prove that the addresses, key
  length or round count, block count, CBC's direction, incoming stack pointer,
  and return address determine each routine's trace through return, and that
  every access stays in its buffers, key schedule, IV, table, stack
  arguments, and frame, or, for the key setup, the code's round constants.
  Each loop's trace is `ENUMERATEL` of its iterations' traces, each a
  function of the iteration's addresses and of whether it is the last.
- `x86_64/ecp_nistz256_point_add_affine.ml` and
  `x86_64/ecp_nistz256_point_add_affinex.ml`:
  `ECP_NISTZ256_POINT_ADD_AFFINE_SUBROUTINE_CORRECT` and
  `ECP_NISTZ256_POINT_ADD_AFFINEX_SUBROUTINE_CORRECT`, rind's proofs that
  aws-lc's mixed additions in `low::x86_64::ecp_nistz256`, its mulq routine
  and its BMI2 and ADX one, called in place, add an affine point to a
  Jacobian one in Montgomery form, as s2n-bignum's `p256_montjmixadd`
  states it, and return either input for the other's infinity. Each proves
  its four field helpers from entry to return, then the body over 17 calls
  to them, with s2n-bignum's field algebra. They assume a 16-byte aligned
  stack at the call, as the System V ABI gives, since the body's MOVDQA
  stores require it, and read the field constants from the static
  `POLY`, whose `align(16)` the body's two PANDs from it require. Each
  Apple routine starts its own section so the helpers' 32-byte alignment
  also aligns the entry. `admin/apple-bytes` checks both copies against
  their Linux objects, including the calls' offsets and `POLY`.
- `armv7/chacha_armv4.ml`: `CHACHA20_CTR32_NOHW_SUBROUTINE_CORRECT` and
  `CHACHA20_CTR32_NEON_SUBROUTINE_CORRECT` prove aws-lc's ChaCha20 routines
  in `low::arm::chacha_armv4` from entry to return for an A32 or T32
  caller. Called in place, each leaves the buffer equal to the fork's RFC
  8439 `chacha20_encrypt` under the key, wrapping 32-bit block counter and
  nonce. The integer theorem covers every nonempty buffer. `CHACHA_DR`
  proves one double round, `CHACHA_ROUNDS` proves all ten, and `CHACHA_LOOP`
  composes the blocks and final byte loop.
  The NEON theorem covers buffers of at least 192 bytes. `CHACHA_NEON_ROUNDS`
  proves ten interleaved double rounds on three vector states and one integer
  state. `CHACHA_NEON_OUT` proves the in-place writes for full and partial
  groups. A remainder of 1–128 bytes after a full group returns to the
  integer loop on a different stack frame. `CHACHA_NEON_HANDOFF` proves
  that the routine restores D8–D15 before reusing their save area.
  Both routines use ADR to reach assembler-local constants.
  `ChaCha20_ctr32_nohw-32..ChaCha20_ctr32_neon` therefore extracts the 32
  bytes before the integer entry through the end of the NEON routine,
  including the integer loop used by the handoff. The theorems assume 4-byte alignment
  of SP, the key pointer and the counter-and-nonce pointer. The code, buffer,
  key, counter and nonce, and stack frame must each fit below 2^32. The
  frame (176 bytes for integer, 256 for NEON) must be separate from the
  other inputs and the code, and the buffer must be separate from the code.
  For both routines, the `_ROUNDS_SAFE` theorems give
  the trace of the ten double rounds, including their loop branches. Each
  double round makes six word loads and six word stores within the 32-byte
  spill area. The `_TAIL_SAFE` theorems give the trace
  of the byte loops: each iteration reads a stack byte and a buffer byte,
  writes the buffer byte, and branches on the number of bytes left.
  `CHACHA20_CTR32_NOHW_SUBROUTINE_SAFE` proves the scalar trace from entry
  to return depends only on the buffer address and length, the two input
  pointers, SP, and the code and return addresses. Its bounds include the
  four-byte slot at the caller's SP containing the counter-and-nonce pointer.
  `CHACHA_NEON_LOOP_SAFE` extends the NEON trace across successive
  256-byte groups, including the output stores and byte tail. It gives
  the public remaining length and buffer address when the routine hands
  up to 128 bytes to the integer loop. `CHACHA20_CTR32_NEON_SUBROUTINE_SAFE`
  proves the same entry-to-return trace contract as the scalar routine,
  including this handoff. Its bounds cover the 256-byte frame, 32 bytes of
  constants, and the caller's four-byte argument slot.
  `Rind/Armv7/ChaCha20Cipher.lean` restates both correctness theorems and
  proves the dispatch's result over them; its module doc names both
  `_SUBROUTINE_SAFE` theorems, which HOL Light checks on their own.
  It also proves counter advancement and the block-zero call that derives
  the one-time Poly1305 key. Without NEON, Poly1305 is HACL\*'s streaming
  `Hacl_MAC_Poly1305`, which rind copies into `low/portable/mac_poly1305.rs`
  so that Aeneas translates it, with its finish's `eq_mask` and `gte_mask`
  copied there too, behind the `low::ct::opaque` barrier the proofs model as
  the identity. `Rind/Armv7/HaclPoly1305Buffer.lean` proves
  the arithmetic of its pending bytes and RFC 8439's accumulator over whole
  blocks, `Rind/Armv7/HaclPoly1305Block.lean` its block init, update, and finish,
  and `Rind/Armv7/HaclPoly1305.lean` the translated `reset`, `update`, and
  `digest` against RFC 8439's tag. `Rind/Armv7/ChaCha20Poly1305.lean` proves
  HACL\*'s `chacha20_init`, composes ChaCha20 with either Poly1305 into RFC
  8439's AEAD, and carries it through `mid::chacha20poly1305` to the public
  `aead::Key` theorems. Disjoint live ranges for the AAD, in-place buffer,
  and Poly1305 state give the cumulative MAC length bound HACL\*'s 32-bit
  length counter needs. `Rind/Armv7/XChaCha20Poly1305.lean` proves HACL\*'s
  HChaCha20 and the subkey against draft-irtf-cfrg-xchacha-03 and carries
  the same glue through `mid::xchacha20poly1305` to `RandomizedNonceKey`'s
  seal and open. Its `Vec<u8>` seal takes at most 2^30 - 16 bytes: the
  `Vec` model tracks no capacity, and below that bound std's amortized
  growth, at most twice the old capacity, stays within armv7's `isize::MAX`
  whatever the capacity, so `extend` appends as the model says.
  `Rind/Armv7/ChaCha20Api.lean` proves `cipher::ChaCha20`'s
  `apply_keystream`, refusing a buffer the 32-bit block counter cannot cover,
  for a buffer in the 32-bit address space.

The fork adds what these proofs need to s2n-bignum: specs from s2n-bignum
pull requests not yet merged, rind's own RFC 8439 spec of ChaCha20,
Poly1305, and ChaCha20-Poly1305, `common/chacha20poly1305.ml`, whose
known-answer tests `admin/prove hol-light` runs, the SHA extensions and
other instructions an s2n-bignum pull request adds to the x86 model, rind's
own additions to it, which `x86/proofs/rind_cosim.ml` checks against the CPU
with the pull request's, and `aarch32/`, an AArch32 model of the A32
instructions armv7's assembly runs, which `aarch32/proofs/simulator.ml`
checks against qemu-arm.
`nix develop .#hol-light --command admin/prove cosim` runs both
cosimulations, on an x86_64 CPU with AVX2.

## verified-garbage's models

[pyca/verified-garbage](https://github.com/pyca/verified-garbage) (VG)
proves its routines in Lean against its own models of x86_64 and aarch64,
and prints each routine from the same Lean code twice: as assembly text, and
as a Rust naked function of machine code from its own encoder. Those models
are VG's trusted base, and VG's CI checks its encoder only against golden
tests, so before a routine rind takes from VG counts as proven, rind checks
both against hardware. `verified-garbage/` holds the models, which
`admin/import-vg-models` copies byte for byte from VG at the commit
`admin/import-vg` pins for VG's code, but for P-256's `CombTable7` and
`GTable9`, which Git ignores: `admin/import-vg-models --tables` writes them
from P-256's arithmetic before any Lean build, and `--check` fails unless
that generator's output is VG's byte for byte (it compares what the
generator computes, not the files in the worktree),
and the cosimulation over them, a Lake package of its own, since the models
import only Lean core. `nix develop .#vg --command admin/prove vg` checks,
for this CPU's target:

- that every instruction of VG's compiled naked functions, and of each `vg_*`
  routine rind vendors, is the instruction its assembly text gives, which
  `admin/vg-bytes` assembles with nixpkgs' LLVM; a branch or call need only
  reach the same instruction or function, since the assembler lays those
  out, and an encoding that differs but disassembles the same is reported;
  each static a vendored routine reaches, through its relocations and those of
  the statics it reaches, has VG's size, bytes, and relocations;
- that each compiled leakage axiom uses the `Prog` constant registered in
  `vg-print` for its routine, and that the text of each `Prog` (aarch64's
  ChaCha20-Poly1305 in `Cosim/Progs.lean`, x86_64's ML-KEM-768 and AES-CTR in
  `Cosim/ProgsX86_64.lean` and its P-256 ECDH with AVX-512 IFMA in
  `Cosim/ProgsX86_64P256.lean`), and of each function it calls, which `vg-print`
  prints, is VG's assembly for it: `admin/vg-bytes --progs` compares them, so
  VG's vendored printer is trusted to print a `Prog` as the text of the code
  it builds, which is not checked;
- that each distinct instruction of VG's code ends, from random states, in
  the state VG's model gives. `Cosim/` parses each instruction's text back to
  every instruction of the model that prints as exactly that text, runs the
  model on random states, weighted toward edge values, with each memory
  operand in a window of the runner's data, and `admin/vg-cosim-runner.rs`
  runs VG's machine code for it on the CPU, or under Intel SDE or
  qemu-aarch64 for an instruction that needs a feature the CPU lacks, and
  compares every register, flag the model defines, and byte of the data.
  A conditional branch is checked for whether it is taken, and a call or
  indirect call with the `ret` that returns from it. A table load is checked
  with random table words at the address it reads.

For each x86_64 straight-line instruction, including rind's extensions,
`Cosim/X86_64.lean` also tries 1,456 fixed start images. Every pair of
general-purpose registers sees every pair from 0, 1, 2, the two signed
64-bit limits, −2 and −1 with all 16 combinations of CF, ZF, SF and OF.
The images rotate zero, all ones and distinct lanes through the vector
registers, and zero, single bits and all ones through the opmasks.
Operand setup replaces address registers as needed to put accesses at
the window edges and at unaligned addresses. RIP-relative operands keep
the address in the encoding. A model fault skips that image and counts
toward the reported total. If the model accepts a misaligned access and
the CPU faults, the check fails. Every block still requires its random
cases to run. This tests the encodings in use, including their masking
modes, without checking equivalence between the Lean and HOL Light models.

Not cosimulated: the `jmp`/`b` and the address of a static (`lea`, or
`adrp` and `add`), which the assembler and linker resolve and the bytes
check covers, and `ret` alone, which each call's case runs. The `prove`
workflow runs it on x86_64 and aarch64, nightly with a new seed.

A gap in what the models allow across instructions is beyond what
cosimulating one instruction at a time can catch. Reviewers found one: a
freed frame's bytes kept their values in the models, so a proof could read
back a value a signal handler may have overwritten on hardware
([pyca/verified-garbage#5321](https://github.com/pyca/verified-garbage/issues/5321)).
VG fixed it in both models before the commit `admin/import-vg` pins.

`Rind/VgChaCha20.lean` proves the keystream of VG's RFC 8439 spec,
`VerifiedGarbage.Spec.ChaCha20`, is `Rind/Spec.lean`'s, and that the spec's
view of the streaming state reads only its 768 bytes.
`Rind/X86_64/VgChaCha20.lean` restates VG's theorems
about the x86_64 ChaCha20 routines rind runs, `Stream.init_verified` and
`Stream.apply_verified` for AVX2 and AVX-512 VL, as one axiom per wrapper in
`low::x86_64::chacha20`, and proves `cipher::ChaCha20` from them, with rind's
own proofs of the two-block kernel and HACL*'s loop, as "What is proven"
lists.
`Rind/Aarch64/VgChaCha20.lean` does the same for aarch64's,
`Stream.init_scrubbed` and `Stream.apply_verified` at its NEON and
SVE2 variants, about the wrappers in `low::aarch64::chacha20`, with rind's
own proof of its NEON code, `Rind/Aarch64/ChaCha20Neon.lean`. Both take what
they share about the key's and counter and nonce's words from
`Rind/VgChaCha20Glue.lean`.

`Rind/X86_64/VgCurve25519.lean` restates VG's theorems about its x86_64
AVX-512 IFMA X25519 and Ed25519 routines, one axiom per wrapper in
`low::x86_64::curve25519_ifma`, over its specs as `Rind/VgCurve25519.lean`
reads them. `Rind/X86_64/X25519.lean` and `Rind/X86_64/Ed25519Ifma.lean`
prove rind's X25519 and Ed25519 from them, as "What is proven" lists.

`verified-garbage/` also holds the `Spec` modules whose definitions the
axioms restating VG's theorems state, such as
`VerifiedGarbage.Spec.Rsa.PrivatePrecompute`, which `Rind/X86_64/VgRsa.lean`
imports, with `VerifiedGarbage.Spec.Rsa` through it, VG's FIPS 203 spec,
`VerifiedGarbage.Spec.MlKem`, which `Rind/VgOutcome.lean` imports, and `VerifiedGarbage.Spec.ChaCha20`,
which `Rind/VgChaCha20.lean` imports, with its contracts, which
`Rind/X86_64/VgChaCha20.lean`'s axioms restate, VG's RFC 7748 and
RFC 8032 specs, `VerifiedGarbage.Spec.X25519` and
`VerifiedGarbage.Spec.Ed25519` with the SHA-512 spec it states, with the
contracts `Rind/X86_64/VgCurve25519.lean`'s axioms restate, and
`VerifiedGarbage.Spec.Pbkdf2.Generic` with the hash and HMAC specs it imports,
which `Rind/VgPbkdf2.lean` proves rind's and `Rind/Aarch64/VgPbkdf2.lean`'s
axioms state. It also holds VG's FIPS 204 spec, `VerifiedGarbage.Spec.MlDsa`,
which rind's ML-DSA theorems are to state, though rind runs none of VG's
ML-DSA code: [the spec tests](#the-spec-tests) run it as they run
rind's own transliterations, and `Rind/VgSha3.lean` proves the SHAKE128 and
SHAKE256 it imports are `Rind/Sha3.lean`'s sponge.
For ML-DSA-44, ML-DSA-65, and ML-DSA-87, `Rind/MlDsaRounding.lean` proves
that the coefficient functions in s2n-bignum's AVX2 and NEON postconditions
for decomposition and hint use agree with VG's Algorithms 36 and 40.
`Rind/<Arch>/MlDsaRoutines.lean` composes these results with the extracted
NEON and AVX2 wrappers, including aarch64's copy before in-place hint use. The scalar
lemmas also cover the integer rounding formula in key generation (Algorithm
35) and the endpoint tests for making a hint in signing (Algorithm 39).
`pointwiseAcc_spec` there proves each multiply-accumulate dispatch, for
the 4, 5, or 7 rows of each parameter set, writes the rows' summed pointwise
products times `2^-32` mod `q`, within `q - 1` in magnitude, when the first
input's coefficients are within `q - 1` and the second's within `9q - 1`,
from rind's HOL Light theorems of its three
blocks, which, unlike s2n-bignum's, let the two borrowed inputs overlap, as
rind's theorem of x86_64's pointwise product does. The same file restates
s2n-bignum's theorems for the NTTs, aarch64's pointwise product, `caddq`, the norm check, `z`'s unpacking, and the rejection sampling
of `ExpandA`'s first 840 bytes and `ExpandS`'s first block, and on x86_64 for
the reduction and `nttunpack`, whose order the AVX2 NTTs keep, with the
kernel checking the tables rind passes against s2n-bignum's, x86_64's
rejection table through the `const fn` that builds it; `Rind/S2nMlDsa.lean`
transliterates their postconditions and bridges the NTTs' to FIPS 204's
Algorithms 41 and 42, which `Rind/MlDsaNtt.lean` puts in closed form.
Each operation's proof is written once, in the `Rind/X86_64/MlDsa*.lean`
files below, over the names both targets' `MlDsaRoutines.lean` give their
routines' specs and their NTT-domain order (`layout`, `nttPoly`), and
`admin/prove` writes aarch64's copy of each, dropping x86_64's hypothesis
`HasAvx2`, that the CPU has AVX2, so that each wrapper runs s2n-bignum's
routine.

`Rind/X86_64/MlDsaCt.lean` and `Rind/Aarch64/MlDsaCt.lean` prove
`VG.ConstantTime` for the three multiply-accumulates on each target and
x86_64's pointwise product, forward and inverse NTTs, and reduction.
The taint checks treat all memory as secret. Two completed executions agree
on branches and addresses given the same argument pointers (and on
aarch64 the same stack pointer). This requires neither separation of the
two shared inputs nor bounds on the operands. The BINSEC regions
`ct_binsec_mldsa_44`, `_65`, and `_87` exercise the Rust wrappers during key
generation and signing. On aarch64, [BINSEC stops at `umaxp` in the last
region](https://github.com/kixel-ai/rind/issues/1606).

`RindIsa/Proven.lean` lists these `asm!` blocks in `provenBlocks`.
`admin/prove lean` compares their encodings, including the loop branches,
with the entire block extracted from each Linux release function and rejects
relocations. `admin/prove vg` cosimulates their instructions and conditions,
including the signed widening multiplies on both targets, NEON's post-indexed
vector accesses, and AVX2's memory forms of VPBROADCASTD and VPERMQ.

`Rind/X86_64/MlDsaVerifyFips.lean` proves ML-DSA verification on each target
for each parameter set: `verify_mu_44`, `verify_mu_65`, and `verify_mu_87`
show `mid::mldsa::verify_internal`, given `μ`, accepts exactly when the public
key and signature have their encoded lengths and VG's `verifyMu` (Algorithm
8 from `μ` on) returns `some true`; `verify_internal_44`, `_65`, and `_87`
state the same against `verifyInternal`, for `μ` computed from the public
key and the formatted message. Each holds for any bounds within which VG's
`ExpandA` and `SampleInBall` finish, since rind's rejection loops read
SHAKE's unbounded output, and whatever the bounds for a signature of the
wrong length or one that fails the checks needing no sampling (`SigShapeOk`:
hints that decode and `‖z‖∞ < γ₁ - β`), which rind refuses before sampling.
Each takes as hypotheses that the CPU runs the
SHA-3 routines (`RunsSha3`) and that `Mcdt::enter`, which sets the
MXCSR mitigation on x86_64 and does nothing on aarch64, returns. They take a
key whose expansion cache owns what its build returns (`Owned`), which
`MlDsaApi.new_spec` and the key pair constructors give the key they make:
from `Rind/ReuseCache.lean`'s hand model of `ReuseCache`, `MlDsaVerify.lean`
proves that `get_or_build` returns nothing or what that build returns
(`kept_of_owned`, and `kept_div_of_owned` for a build
that may diverge).
`verify_internal_44_returns` through `verify_internal_87_returns` assume no
bounds: whenever `verify_internal` returns, some bounds make `verifyInternal`
return its verdict, or it refused, before sampling, a signature of the wrong
length or one that fails `SigShapeOk`, which `verifyInternal` rejects within
every bound that lets it finish (`VerifyReturns`). So rind refuses such a
signature even where FIPS 204's `ExpandA` or `SampleInBall` never finishes,
and otherwise does not return when no bounds let them finish. Beneath
them, for any parameter set whose constants meet their hypotheses,
`Rind/X86_64/MlDsaVerify.lean` proves
`verify_internal`, `verify_expanded`, and `expand_public`;
`MlDsaExpand.lean` `ExpandA` (Algorithm 32), over `Rind/MlDsaSample.lean`'s
closed form of `RejNTTPoly`; `MlDsaPack.lean` `pkDecode`'s `t1` and
`sigDecode`'s `z`, over `Rind/MlDsaCoding.lean`'s bitwise packings;
`MlDsaHints.lean` `HintBitUnpack`, over `Rind/MlDsaHints.lean`'s closed form;
`MlDsaW1.lean` `UseHint` and `w1Encode`; and `MlDsaBall.lean`
`SampleInBall`.

`Rind/X86_64/MlDsaApi.lean` proves the signature API above them:
`verify_44`, `verify_65`, and `verify_87` show `rind::ml_dsa::PublicKey::verify`
of a key holding its bytes and `tr = H(pk, 64)`, which `new_spec` shows
`PublicKey::new` returns for an encoding of the parameter set's length, is
FIPS 204's `ML-DSA.Verify` (Algorithm 3): it accepts exactly when the
context has at most 255 bytes (`formatMessage`), the signature its length,
and `verifyInternal` of the formatted message accepts. Aeneas cannot
translate a parameter set's `Params` impl, so each theorem takes it as an
argument that `IsSet` and `IsImpl` describe, a hand model of the `params!`
macro and of the arrays' `ByteArray` impl, which the file quotes and
`admin/prove` checks are unchanged; each also takes as a hypothesis that
the entry guard returns. `verify_44`, `verify_65`, and `verify_87` take a
key whose expansion cache owns its build (`Owned`), which `new_spec` and
the key pair constructors conclude. `verify_44_returns`, `verify_65_returns`,
and `verify_87_returns` state the same with no bounds, as
`verify_internal_*_returns` do.

`Rind/X86_64/MlDsaKeygen.lean` proves ML-DSA key generation:
`keygen_44`, `keygen_65`, and `keygen_87` show `mid::mldsa::keygen` writes
exactly the public and private keys VG's `keyGenInternal` (Algorithm 6)
returns for the seed `ξ`, for any bounds within which its `ExpandA` and
`ExpandS` finish, taking `RunsSha3`, `Mcdt::enter` returning, and `IsSet` as
hypotheses. Beneath them, `keygen_spec` holds for any parameter set whose
constants meet its hypotheses, over `MlDsaExpandS.lean` `ExpandS` (Algorithm
33), over `Rind/MlDsaSample.lean`'s closed form of `RejBoundedPoly`;
`MlDsaKeyPack.lean` `BitPack` of `s₁`, `s₂`, and `t₀`, `SimpleBitPack` of
`t₁`, and `Power2Round` (Algorithm 35); and `MlDsaComputeT.lean`
`t = NTT⁻¹(Â ∘ NTT(s₁)) + s₂`.

`Rind/X86_64/MlDsaKeyPair.lean` proves the key pair API above `keygen`:
`from_seed_44`, `from_seed_65`, and `from_seed_87` show
`rind::ml_dsa::KeyPair::from_seed` of a 32-byte seed `ξ` keeps `ξ` and the
private key `keyGenInternal` returns, a public key holding its public key
and `tr = H(pk, 64)`, as `MlDsaApi`'s `verify_*` take it, and the expanded
polynomials `MlDsaSignApi`'s `sign_*` read (`Holds`), and refuses a seed of
another length; `generate_44`, `generate_65`, and `generate_87` show
`KeyPair::generate` is the same of the 32 bytes the system random source
draws (`ML-DSA.KeyGen`, Algorithm 1), and refuses a failed draw. Each takes
`IsKeygen`, the hand model of the `params!` macro's `keygen` that `MlDsaApi`
quotes, as a hypothesis. `from_seed_44_returns` through `generate_87_returns`
assume no bounds: whenever `from_seed` or `generate` returns a key pair, some
bounds make `keyGenInternal` return its keys, so rind returns no key pair that
FIPS 204's unbounded loops would not. They rest on `keygen_diverges`: `keygen`
does not return when no bounds let `ExpandA` and `ExpandS` finish, from each
sampler's own such lemma, proved by fixpoint induction (`dspec_induction`).

`Rind/X86_64/MlDsaSignFips.lean` proves ML-DSA signing:
`sign_mu_44`, `sign_mu_65`, and `sign_mu_87` show `mid::mldsa::sign_internal`,
given `μ` and `rnd`, succeeds and writes exactly the signature VG's `signMu`
(Algorithm 7 from `μ` on) returns, for a private key whose expanded
polynomials `keygen` stored (`Holds`: `Â`, and `ŝ₁`, `ŝ₂`, and `t̂₀` in the
NTT routines' domain), for any bounds within which its `ExpandA`,
`SampleInBall`, and signing loop finish, the last within `κ`'s 16 bits; and
returns `Fault` when, within bounds whose signing bound is rind's own limit,
`signAttempts`, the `65535 / ℓ` attempts rind's `MAX_KAPPA` limit (`κ + ℓ ≤ 65535`) allows, past FIPS 204
Appendix C's minimum of 814 (`minBounds_le_signAttempts`), every attempt
rejects (`SignMuOutcome`). As for key generation, these say nothing of inputs
on which a loop never finishes.
`sign_mu_44_returns` through `sign_mu_87_returns` assume bounds only for
`ExpandA` and state the loop at `signAttempts` (`SignsOrRejects`): whenever
`sign_internal` returns `Ok`, some `SampleInBall` bound makes `signMu`, with
that many attempts, return its signature, and otherwise it returns `Fault`
and some bound makes every one of those attempts reject (`signMuRejects`). An
attempt whose `SampleInBall` finishes within no bound does not return
(`attempt_diverges`), and `SampleInBall` returns the same within any larger
bound, so one bound serves every attempt the loop ran. Beneath them,
`MlDsaSign.lean` proves one iteration of the signing loop: `w` row by row,
`Decompose`, `w1Encode`, and `c̃`; `z = y + c s₁` and its norm check;
`w₀ - c s₂` and its check, which `Rind/MlDsaSigning.lean` shows are
Algorithm 7's `LowBits(w - c s₂)` and its check; the hints, with
`HintBitPack` and the `ω` check; and the signature's layout, `sigEncode`.
`MlDsaMask.lean` proves `ExpandMask` (Algorithm 34) and `MlDsaPackZ.lean`
`BitPack` of `z`. `Rind/X86_64/MlDsaSignApi.lean` proves the API above
them: `sign_44`, `sign_65`, and `sign_87` show `rind::ml_dsa::KeyPair::sign`
of a key pair holding what `sign_internal` reads of its private key (`Signs`),
as `from_seed`, `generate`, and loading an expanded private key leave it, is
FIPS 204's hedged `ML-DSA.Sign` (Algorithm 2). It refuses a context over 255
bytes, then a failed draw of `rnd` from the system random source, and
otherwise returns `signInternal` of the formatted message and `rnd`, or
`Fault` where every attempt at rind's limit rejects. The draw
is a hypothesis, and `IsSign` is the hand model of the `params!` macro's
`sign`. `sign_44_returns`, `sign_65_returns`, and `sign_87_returns` show
that whenever `KeyPair::sign` returns, it refused as above, returned a
signature that `signInternal` of the formatted message `M′` and `rnd` returns
at rind's attempt limit within some `SampleInBall` bound, or returned `Fault`
where every attempt rejects within one (`SignReturns`), for a key pair whose `ExpandA` finishes within the bounds it holds `Signs`
for, as one from `from_seed` or `generate` does (`keyGen_expandA`), and one
`from_secret_key` loads (`from_secret_key_*_returns`).

On x86_64 with AVX2 and on aarch64, `MlDsaStream.lean` proves
`KeyPair::signer` and `PublicKey::verifier` reject contexts over 255 bytes
with `WrongLength` (one-shot verification uses `BadSignature`).
For every list of chunks, including empty chunks, `sign_mu` and `verify_mu`
show that `Signer::sign` and `Verifier::verify` after those updates pass
`μ = H(tr ‖ M′, 64)` for the concatenated message to the same internal
operations. The concatenation need not fit in a slice. When it does,
`sign_eq` and `verify_eq` prove equality with the one-shot results for the
same random draw and a valid context. The key pair invariant `Valid` ties
the public key hash the signer absorbs to the private key's stored `tr`.

`Rind/X86_64/MlDsaLoad.lean` proves loading an expanded private key:
`from_secret_key_44`, `from_secret_key_65`, and `from_secret_key_87`
show `mid::mldsa::KeyPair::from_secret_key` refuses a key of the wrong length
and one that fails mldsa-native's `mld_sign_pk_from_sk` checks (`SkValid`:
`skDecode`'s `s₁` and `s₂` within `η`, and its `t₀` and `tr` those
`t = NTT⁻¹(Â ∘ NTT(s₁)) + s₂` and the public key `pkEncode(ρ, t₁)` give),
and otherwise keeps it with the expanded polynomials `Holds` describes,
which `sign_*` take, and returns that public key, for any bounds within
which `ExpandA(ρ)` finishes. `from_secret_key_44_returns` through
`from_secret_key_87_returns` assume no bounds: whenever `from_secret_key`
returns, it refused a key of the wrong length or some bounds within which
`ExpandA(ρ)` finishes give what it returned, as `public_key_from_secret` does
not return when none do (`public_key_from_secret_diverges`). `keyGen_loads`
shows every private key `keyGenInternal` writes passes the checks and gives
back its public key.
Beneath them, `public_key_from_secret_spec` holds for any parameter set whose
constants meet its hypotheses, over `unpack_eta_spec`, `BitUnpack(·, η, η)`
(Algorithm 19). `IsLoad` is the hand model of the `params!` macro's
`public_key_from_secret`.

On both targets, `MlDsaPkcs8.lean` proves what `KeyPair::from_pkcs8` returns
for all three parameter sets. It proves the loader returns whenever the
required sampling finishes. Malformed DER and a wrong length for the seed
or standalone expanded key require no sampling. When both fields are present,
the loader checks the expansion's length and contents after key generation.
`Rind/Der/Keys.lean` proves the shared decoder reads
only DER for RFC 9881's seed, expanded key, or sequence of both inside RFC
5958's OneAsymmetricKey. It requires the parameter set's OID and absent
parameters. Attributes remain opaque. `HasOid` links the quote-checked
parameter sets to the constants proved in `Rind/Der/Oid.lean`. The loader
checks an expansion against the seed byte for byte when both are present,
applies `SkValid` when the seed is absent, and checks any v2 public key
against the derived one. All successes establish `Valid`, preserving the
seed exactly when present.

On both targets, `MlDsaSpki.lean` proves what `PublicKey::from_spki` returns
for all three parameter sets (`from_spki_44`, `from_spki_65`, `from_spki_87`),
with no sampling, so it always returns. It refuses malformed DER, another
algorithm, present parameters, and a key of the wrong length (`Loads`). A key
it returns is the SPKI's bytes, whose DER is exactly a `SubjectPublicKeyInfo`
naming the parameter set's OID with absent parameters around them
(`loads_der`, over `Rind/Der/Keys.lean`'s `decodeSpki_der`). Its `tr` and
expansion cache meet the key hypotheses of `MlDsaApi`'s `verify_*`
(`holds_verifies`).

A pin that changes the
ChaCha20 or PBKDF2 specs, or VG's SHAKE128 or SHAKE256, needs no review
of them: what rests on ChaCha20's is stated over `Rind/Spec.lean`, and
`Rind/VgPbkdf2.lean` and `Rind/VgSha3.lean` prove PBKDF2's, its hashes', and
SHAKE's equal to rind's, so a
change their proofs cannot absorb fails the Lean build. A
pin that changes the others, VG's SHA3-256 and SHA3-512 among them, which its
FIPS 203 spec hashes with, shows the change in its diff, against which that
re-pin must review the adaptation, for a change to the spec, and the axioms,
for one to the contracts. Every re-pin also updates the axioms' links to VG's
theorems and checks the corresponding declarations in `admin/vg-citations.toml`.
In `admin/prove vg`, `admin/vg-binding` checks which theorem covers each
routine `admin/vg-bytes` checks. Each axiom names the contract VG's generated
documentation gives its routine and links to a file naming that contract.
It also cites the pinned declarations listed in `admin/vg-citations.toml`,
including the artifact's registration and verified proof, and the variant
selection when VG shares an artifact across routines. Axioms for VG's internal routines
cite their proofs directly.
Every root in `admin/import-vg` needs its own binding or an explicit `UNCOVERED`
entry. Routines called only by other VG routines can be covered through the
calls in VG's text. The checker also scans VG's Lean source for `sorry` and
`axiom`. VG emits each
routine from an artifact whose `Verified` proof its emitter checks rests on
Lean's standard axioms, so a routine's theorem is its artifact's, and the
axiom's docstring is where rind says which. What this does not check is that
the theorem's statement is the axiom's: a reviewer reads that, as the
paragraphs above say.

`Rind/<Arch>/VgP256.lean` restates VG's contracts for the P-256 public key,
ECDH, and ECDSA verification routines rind runs, one axiom per wrapper in
`low::<arch>::p256_vg`, over `VerifiedGarbage.Spec.EcKey`, `Spec.Ecdh`, and
`Spec.Ecdsa`, whose contracts `admin/import-vg-models` vendors too.
`Rind/VgNist.lean` proves those specs are rind's for any VG curve that
`Matches` one of rind's NIST curves: VG's points add and multiply as
`nist.add` and `nist.pow`, through Mathlib's group of points
(`Rind/NistGroup.lean`), its key validation is `nist.OnCurve`, its octet
strings `beNat`'s, and its ECDSA verification `nist.ecdsaVerifies`.
`Rind/VgP256.lean` proves VG's P-256 matches rind's, and its ECDH is
`p256Pow`'s x-coordinate. `Rind/<Arch>/VgP384.lean` restates VG's contracts
for the P-384 public key and ECDSA verification routines, over
`VerifiedGarbage.Spec.EcKey.P384` and `Spec.Ecdsa.Verify.P384`, and
`Rind/VgP384.lean` proves VG's P-384 matches rind's. The P-256 and P-384
theorems below rest on them.
The axiom in `Rind/X86_64/VgP256Ct.lean` states `VG.ConstantTime` of
x86_64's ECDH with AVX-512 IFMA, over `Cosim/ProgsX86_64P256.lean`'s `Prog` of it (the
routine and the scrub VG appends, from the vendored `Impl/` closure, whose
two tables of points `admin/import-vg-models --tables` writes and checks are
VG's), which `vg-print` and `admin/vg-bytes --progs` bind to VG's assembly
text; no theorem about rind's wrappers uses it. It stands for the routine's
leakage where `low::x86_64::p256_vg::ct_binsec_p256_ifma_ecdh` checks the
Rust around it under BINSEC, the routine stubbed by its contract, in place of
an SDE trace. Since `Rind.X86_64.Axioms` imports it, and so reaches the
ignored tables, a direct Lake build or an editor session needs
`admin/import-vg-models --tables` run first, as `admin/prove` does.

`Rind/VgPbkdf2.lean` proves VG's SHA-1, SHA-256, SHA-384, SHA-512, HMAC,
and PBKDF2 specs, which `VerifiedGarbage.Spec.Pbkdf2.Generic` imports, are
`Rind/HashSpec.lean`'s and `Rind/Sha2.lean`'s, PBKDF2's refusing a key longer
than `2^32 - 1` blocks as VG's does. `Rind/Aarch64/VgPbkdf2.lean` restates
VG's theorems about the aarch64 PBKDF2 routines rind runs, each variant's
`pbkdf2F`, as one axiom per hash about `low::aarch64::pbkdf2_vg::Pbkdf2::derive`,
and `Rind/Aarch64/Pbkdf2Vg.lean` proves `pbkdf2::Secret` from them, as "What
is proven" lists. `Rind/Aarch64/VgSha512.lean` restates VG's theorem about
its SHA-512 block function for the SHA-512 instructions, an internal routine
whose contract, `compressAArch64`, is in VG's proofs, as an axiom about
`low::aarch64::sha512::compress_hw`, from which it proves the wrapper
computes `Rind/Sha2.lean`'s `compress`.

`Rind/X86_64/VgHmac.lean` restates VG's contract for HMAC-SHA-384's and
HMAC-SHA-512's key setup with AVX-512 FP16, `initAnyKeyContract` of `sha384I`
and `sha512I`, as one axiom per wrapper in `low::x86_64::hmac_vg`. The
two arrays it returns hold the hash values of `K₀ ⊕ ipad` and `K₀ ⊕ opad`
after one block. From these arrays and the translated Rust that builds the
states, it proves that `HmacKey::with_key` keys HMAC as
`HmacKey::new` does. `Rind/X86_64/Axioms.lean` pins the dependencies of the
HMAC API theorems. aarch64, portable, and mcu get no joint pad states from
`low::generic::hmac_vg`. `admin/prove` writes their `VgHmac.lean` and
`HmacDispatch.lean`.

`Rind/VgOutcome.lean` and `Rind/<Arch>/VgMlKem.lean` restate VG's contracts
for the ML-KEM-768 routines rind runs as one axiom per wrapper in
`low::<arch>::mlkem768_vg`. Each states only what the wrapper returns,
not VG's wipe of its scratch or what the routine may leak. The contracts
they restate, VG's `Spec/MlKem/Contract.lean` and `Spec/MlKem/EncapsH.lean`,
are vendored by `admin/import-vg-models` with the modules of VG's `Impl/` the
x86_64 leakage axioms below need, so a re-pin that changes them fails
`admin/import-vg-models --check`. `MlKemKem.encaps_mitigated_fips` and
`parse_mitigated_fips`, `MlKemDecapKey.keygen_mitigated_fips`,
`decaps_undecoded_fips`, and `decaps_parsed_fips`, and the `MlKemApi`
theorems over them, rest on them, with rind's glue in `mid/mlkem.rs` and its
fallback to rind's arithmetic proven around them. The ten axioms in
`Rind/X86_64/VgMlKem768Ct.lean` state `VG.ConstantTime` of x86_64's key
generation and decapsulation with AVX-512 and of encapsulation, with `H(ek)`
given or not, at each of its four widths, over `Cosim.ProgsX86_64`, VG's own
`Prog` terms (each function as VG emits it with its cleanup, `Fn.keyGen` and
the others), which `vg-print` and
`admin/vg-bytes --progs` bind to VG's assembly text; no theorem about rind's
wrappers uses them. They stand for the routines' leakage where
`mid::mlkem::ct_binsec_mlkem768_vg` checks the Rust around them under BINSEC,
each AVX-512 routine stubbed by its contract, in place of an SDE trace.
The axiom in `Rind/X86_64/VgP256Ct.lean` states `VG.ConstantTime` of
`vg_ecdh_p256_ifma` under VG's `exchangeContract`, whose public data are its
pointer arguments and the peer's public key, the only buffer whose contents
may affect timing, over VG's own `Impl.Ecdh.X86_64.Fn.exchangeP256Ifma`,
which `vg-print` and `admin/vg-bytes --progs` bind to VG's assembly text in
the same way; no theorem about rind's wrapper uses it, and
`low::x86_64::p256_vg::ct_sde_p256_ifma_ecdh` still traces that wrapper.

`Rind/Aarch64/VgChaCha20Poly1305.lean` restates VG's theorems about the
aarch64 SVE2 and NEON ChaCha20-Poly1305 routines rind runs, `Fn.sealWhole` and
`Fn.openZero` at each variant (`seal_framed` and `open_framed` with the
clearing of their stack and registers), as one axiom per wrapper in
`low::aarch64::chacha20poly1305`, over VG's AEAD spec,
`VerifiedGarbage.Spec.ChaCha20Poly1305` with its ChaCha20 and Poly1305
specs, which `Rind/VgChaCha20Poly1305.lean` imports and proves is
`Rind/Spec.lean`'s, so a re-pin that changes the spec fails there. Each axiom
states only what the wrapper returns, not VG's wipe of its stack scratch or
what the routine may leak. The contracts they restate, VG's
`Spec/ChaCha20Poly1305/Contract.lean`, are vendored by `admin/import-vg-models`
with the modules of VG's `Impl/` they need, so a re-pin that changes them
fails `admin/import-vg-models --check`. The two leakage axioms in
`Rind/Aarch64/VgChaCha20Poly1305Ct.lean` state `VG.ConstantTime` of the SVE2
seal and open over `Cosim.Progs`, VG's own `Prog` terms, and `vg-print` with
`admin/vg-bytes --progs` binds those terms to VG's assembly text.
`Rind/X86_64/VgChaCha20Poly1305.lean` restates VG's theorems about the x86_64 AVX-512 IFMA routines the same way, VG's
theorems `ScrubFn.seal_scrubbed` and `ScrubFn.open_scrubbed` at the `ifma`
variant, which add the clearing of the routines' stack and registers to
`Shared.seal_verified` and `Shared.open_verified`, as one axiom per wrapper in
`low::x86_64::chacha20poly1305`.

### rind's own proofs on VG's models

New proofs of the assembly rind runs are Lean theorems on VG's models, as
VG's own are, about the bytes rind's build emits. VG's aarch64 model lacks
some of what aws-lc's code uses, so `verified-garbage/RindIsa/AArch64.lean`
extends it, trusted as VG's is: its state is VG's with the frame pointer
`x29`, and its instructions are VG's, with VG's semantics, and LD1 and ST1 of
one to four registers, aws-lc's frame of `x29` and `x30`, and the rest of
what aws-lc's NEON ChaCha20-Poly1305 uses (LD4R, CMP, SUBS, and ADDS of an
immediate, AND of a bit mask, ADC of the zero register, NEG, MOV between
registers, post-index LDP, byte loads and stores, UMOV of a byte, and STP
and LDP of `d` registers through `sp`), and what the main loops of aws-lc's
eight-way AES-192-GCM kernels use (LDP and STP of `q` registers, LDR of a
`d` register, and CMP of two registers). For mlkem-native it also models
LD2, 8-byte ST1, MOVI of a byte and SQRDMULH of 32-bit lanes, and accepts
negative offsets for LDP of `q` registers. Its branches are VG's CBZ and CBNZ
and B.cond on the flags, and it lays an `ite` out as a branch to the `then`
code placed after the `else` code and a jump over it, or, with no `then`
code, a branch past the `else` code, and a `loop` as its body and a branch
back. Each routine is
a `Code` program there, such as `RindIsa/AArch64/Sha256Hw.lean`'s, which
`RindIsa/Proven.lean` lists with the Rust path of the naked function it is
and the statics it reads. `admin/prove lean` builds `rind-asm`, which prints
each program's machine code from the model's encoder, its `adrp` and `add`
relocations, and each static's leading bytes, and fails unless rind's Linux
release build emits the same: the function's `.text`, its relocations against
the static's `.rodata`, and the static's bytes. `admin/prove vg` cosimulates
each distinct instruction and branch condition of those programs
(`Cosim/Rind.lean`, `--rind`) as it does VG's, comparing `x29` too, but for
the `adrp` and `add` the linker fills and the final `ret`, as VG's are not.
A loop rind proves ahead of its function is in `provenLoops` with that
function's Rust path. `rind-asm` lays out its body and closing branch.
`admin/prove lean` fails unless the function's `.text` holds those words in
a row and has no relocations, since a relocated word's immediate is zero until
link time, and `admin/prove vg` cosimulates its instructions and branch condition.
On both targets, `rind-asm` also prints the bytes of each `provenBlocks` entry.
The release check matches the whole relocation-free inline block, excluding
the compiler's prologue, epilogue and return. The cosimulation includes the
block's instructions and branch conditions.

`verified-garbage/RindIsa/X86_64.lean` extends VG's x86_64 model the same
way: its state is VG's with `lo`, the lowest address the stack may reach, and
it adds the push, `lea`, `neg`, `dec`, `shrd`, aligned 128-bit load and
store, and `ja` aws-lc's code uses, and the rest of what aws-lc's AVX2
ChaCha20-Poly1305 seal uses (pop, `add` and `sub` of `rsp`, `inc`, `cmov` on
its own conditions, the signed branches and `jbe`, SSE4.1's byte insert and
extract and `pextrq`, legacy SSE instructions with an aligned memory
source, aligned `vmovdqa`, and operands RIP-relative to a static, which
address memory as any other), a stack pointer move that claims the region it
passes over as writable and forgets what a release leaves below it, and the
padding (`.align` and the `jmp` over it), which runs as no instructions. It
lays out `ite` and `loop` as the AArch64 model does. For BoringSSL's AVX2
AES-GCM code it adds `vpshufd` from memory and RIP-relative operands
(`rip`) that read the start of a static, as the words the program names,
leaking offset 0 as VG's table instructions do, among them a `vmovdqu` of
one, and `prefetcht0`, which changes no state and leaks its address; and
for its AVX-512 key
setup `vpternlogd` and `vbroadcasti32x4` of a static, the EVEX forms
`vpxord` of `ymm` registers, `vshufi64x2`, and `vmovdqu8` to memory, and a
32-bit `dec`; for its AVX-512 update kernels EVEX.512 forms of all 32 vector
registers, of a static, and from memory, `vmovdqu8` loads and the opmask
registers `k1`–`k7` its masked `vmovdqu8` loads, stores, and moves read and
`kmovq` alone writes, a masked access leaking its mask with its address,
`bzhi`, and `vpxord` of `xmm` registers. For mlkem-native it adds `vmovd`,
`vpextrw`, `vpackuswb`, `vpmaddubsw` and `vpblendvb`. For s2n-bignum's ML-KEM
and Keccak it adds `endbr64`, `mov` and `and` into `rsp`, `not`, `xchg`, `rol`,
`vmovsldup`, register `vmovdqu`, loads with `vmovq`, `vpinsrq`, `vpbroadcastq`,
`vpermd` and `vpermq`, and stores with `vmovq` and `vmovhpd`.

`admin/prove lean` compares each naked x86_64 function's bytes and
relocations with the Linux build the same
way, `rind-asm x86_64` printing them: the function must be the whole of its
own section, and each RIP-relative operand's `R_X86_64_PC32` relocation must
reach the static it names, with the program's addend, whose bytes must begin
with the program's words. `admin/prove vg` cosimulates its instructions and
branches (`Cosim/RindX86_64.lean`), a `rip` operand reading words placed
after its instruction and any other RIP-relative operand's displacement
pointed at the data the case compares, but for the padding, whose bytes that
comparison checks; its cases compare the opmask registers too, which the
runner loads and stores where the CPU has AVX-512, and VG's, whose model has
none, do not.

- `Rind/X86_64/S2nMlKemCt.lean` and `S2nKeccakCt.lean` prove
  `VG.ConstantTime` for s2n-bignum's x86_64 ML-KEM NTT and inverse,
  base products for all three ranks, multiplication cache, conversion to
  Montgomery form, conversion to and from bytes, unpack, and both scalar
  and four-way Keccak-f1600. In two fault-free runs the pointers alone
  determine branches and addresses. No shared inputs need be disjoint.
  Scalar Keccak spills its loop count just past its 200-byte scratch
  state. The proof requires that spill to be separate from the caller's
  mutable state and proves both rounds' stores miss it even as the state
  pointers swap. BINSEC checks the surrounding Rust in the three
  `ct_binsec_mlkem` parameter sets and `ct_binsec_digest`.
- `Rind/X86_64/Mul4xProof.lean`: `bn_mul4x_mont_correct`, that
  `low::x86_64::mont::bn_mul4x_mont`, aws-lc's 4x Montgomery multiplication
  without BMI2 and ADX, run from a state its `Pre` holds of (a width `k`
  that is a multiple of four from eight and below `2^32`, `n0` the
  `-m⁻¹ mod 2^64` of `m`, `a` below `m`, writes to `rp` only, `rp` disjoint
  from `m`, every argument outside the `8k + 1104` bytes below the stack
  pointer it owns, and room for that frame above `lo`), writes the Montgomery
  product `a·b·2^(-64k) mod m` to `rp`, below `m`, returns 1, and changes no
  other memory outside that frame and no register SysV makes the callee
  save; that its trace is a function of its pointers, width, and stack
  pointer (`ConstantTime`); and that some state meets `Pre`. The other
  `Mul4x*` files build it: `Mul4xModel` the words a pass computes,
  `Mul4xRun` the tactics that run a block, which `Mulx4x*` and `Sqrx8x*`
  share, `Mul4xAsm` and `Mul4xHeadAsm` the program's blocks, `Mul4xHead` the
  prologue and page walk, `Mul4xLoop` and `Mul4xOuter` the passes,
  `Mul4xSub`, `Mul4xTailAsm`, and `Mul4xFinal` the subtraction and the
  constant-time copy.
  `Rind/X86_64/RsaMont.lean` proves `mul4x_spec` from `mul4x_spec_generated`.

- `Rind/X86_64/Mulx4xProof.lean`: `bn_mulx4x_mont_correct`, the same of
  `low::x86_64::mont::bn_mulx4x_mont`, aws-lc's 4x Montgomery multiplication
  by `mulx`, `adcx`, and `adox`, which `mul4x` runs given BMI2 and ADX, for a
  width below `2^29`, since the routine scales it to bytes in 32 bits, and a
  frame of `8k + 248` bytes, 128-byte aligned. The other `Mulx4x*` files
  build it: `Mulx4xModel` the words a pass computes, `Mulx4xAsm` the passes'
  blocks, `Mulx4xHead` the prologue, page walk, and frame's slots,
  `Mulx4xLoop` and `Mulx4xPass` the passes, and `Mulx4xTail` and
  `Mulx4xFinal` the subtraction and the constant-time copy, over
  `Mul4xSub`'s selection.
  `Rind/X86_64/RsaMont.lean` proves `mulx4x_spec` from `mulx4x_spec_generated`.

- `Rind/X86_64/Sqrx8xInternal.lean`: `bn_sqrx8x_mont_correct`, the same of
  the Montgomery square of `low::x86_64::mont::bn_sqrx8x_mont`, rind's copy
  of aws-lc's `bn_sqr8x_mont` that always squares by `bn_sqrx8x_internal`
  (`RindIsa/X86_64/Sqrx8xMont.lean`), which `sqr8x` runs given BMI2 and ADX,
  for a width that is a multiple of eight from eight and below `2^29`, a
  frame of `48k + 184` bytes, and a stack pointer below `2^63`, as every
  user-space stack is, since the squaring's carry chain needs its frame not
  to straddle `2^63`. The routine calls `bn_sqrx8x_internal`
  (`RindIsa/X86_64/Sqrx8x.lean`), rind's structured copy of aws-lc's, which
  `rind-asm` and `admin/prove` check is the function the call's relocation
  names. `bn_sqrx8x_internal_correct` proves its contract, `Sqrx8xSpec`'s
  `InPre` and `InPost`: it leaves `(a² + Q·m)/2^(64k)` for some `Q` below
  `2^(64k)` in the frame's upper `k` words and a carry bit in `rax`, with a
  trace of its width, pointers, and frame alone. The other
  `Sqrx8x*` files build it: `Sqrx8xSetup` the entry and the frame's zeroing,
  `Sqrx8xTri*`, `Sqrx8xRow`, `Sqrx8xPass`, and `Sqrx8xOuter` the triangle of
  cross products, `Sqrx8xShift*` their doubling and the squares' sum,
  `Sqrx8xSquare` those joined, `Sqrx8xRed*` the reduction, and
  `Sqrx8xMontHead`, `Sqrx8xMontTail`, `Sqrx8xMontFinal`, and
  `Sqrx8xMontProof` the routine around the call, its subtraction, and its
  constant-time copy.
  `Rind/X86_64/RsaMont.lean` proves `sqrx8x_spec` from `sqrx8x_spec_generated`.

- `Rind/X86_64/Sqr8xInternal.lean`: `bn_sqr8x_mont_correct`, the same of
  `low::x86_64::mont::bn_sqr8x_mont`, rind's copy of aws-lc's `bn_sqr8x_mont`
  that squares by `bn_sqr8x_internal` (`RindIsa/X86_64/Sqr8xMont.lean`),
  which `sqr8x` runs without BMI2 and ADX, with the same width, frame, and
  stack pointer bounds, and `n` ending below the top of the address space,
  as no Rust slice's end is null, since the reduction compares a pointer into
  `n` with its end. It runs `bn_sqrx8x_mont`'s blocks but its setup and
  post, and calls `bn_sqr8x_internal` (`RindIsa/X86_64/Sqr8x.lean`), rind's
  structured copy of aws-lc's, which `rind-asm` and `admin/prove` check is
  the function the call's relocation names. `bn_sqr8x_internal_correct`
  proves its contract, `Sqr8xSpec`'s `InPre` and `InPost`: as
  `bn_sqrx8x_internal` does, it leaves `(a² + Q·m)/2^(64k)` for some `Q`
  below `2^(64k)` in the frame's upper `k` words and a carry bit in `rax`,
  with a trace of its width, pointers, and frame alone. The other `Sqr8x*` files build it: `Sqr8xAsm` the
  run tactic, `Sqr8xSpec` the phases' contracts, `Sqr8xTri*` the triangle of
  cross products, `Sqr8xShift*` their doubling and the squares' sum,
  `Sqr8xRed*` the reduction, and `Sqr8xMontTail` and `Sqr8xMontProof` the
  routine around the call.
  `Rind/X86_64/RsaMont.lean` proves `sqr8x_spec` from `sqr8x_spec_generated`.

- `Rind/X86_64/PolyHashAdProof.lean`: `poly_hash_ad_internal_correct`, that
  rind's copy of aws-lc's AAD hash `poly_hash_ad_internal`, laid out as
  structured code (`RindIsa/X86_64/PolyHashAd.lean`), which each of rind's
  copies of aws-lc's x86_64 seal and open inlines, run from a state its `Pre` holds of
  (`rcx` pointing to `r8` bytes of AAD, readable if there are any, and `rbp`
  to `r`'s two words, each below `2^60` as clamping leaves them), leaves in
  `(r10, r11, r12)` an accumulator below `5 · 2^128` that is, modulo `p`,
  RFC 8439's with that `r` over the AAD zero-padded to whole blocks
  (`padBlocks`), and
  changes no memory and no register but `rax`, `rdx`, `rcx`, `r8`, `r9`, and
  `r10` to `r15`; that its trace is a function of the AAD's address and
  length and `r`'s address (`ConstantTime`); and that some state meets
  `Pre`. `Rind/Poly1305Limbs.lean` holds what the x86_64 and aarch64 proofs
  of aws-lc's one-pass routines share: `padBlocks`, the three limbs and the
  partial reduction both keep the accumulator below `5 · 2^128` with, and
  memory as bytes.
  `PolyHashAdModel` proves the limbs aws-lc's `poly_mul` computes are that
  reduction of the product (`limbs_reduceT` the reduction alone, which its
  `mulx` multiply shares), and `PolyHashAdAsm` runs the program's blocks,
  the add of a block from any memory operand built on registers other than
  `r10`, which the add changes (`addAt_ok`), among them.
  No axiom restates it yet: the proofs of seal and open that inline it will.

- `Rind/X86_64/GcmInitAvx2.lean`: `gcm_init_vpclmulqdq_avx2_correct`, that
  `low::x86_64::aes_gcm_vaes::gcm_init_vpclmulqdq_avx2`, BoringSSL's key
  setup for its AVX2 AES-GCM routines, run from a state its `Pre` holds of
  (reads of the key's 16 bytes, writes of the table's 256, the return
  address outside the table), writes H^8 down to H^1 of the key at `rsi`,
  each shifted as Vale's `shift_key_1` does, to the table's first 128 bytes
  and each one's halves XORed, in BoringSSL's order, to the next 64, and
  changes no other memory, the table's last 64 bytes included, and no
  general register; that its trace is a
  function of its two pointers (`ConstantTime`); and that some state meets
  `Pre`. `VaesKey.lean` connects the assembly's outputs to the Rust table.

- `Rind/X86_64/GcmInitAvx512.lean`: `gcm_init_vpclmulqdq_avx512_correct`,
  the same of `low::x86_64::aes_gcm_vaes::gcm_init_vpclmulqdq_avx512`,
  BoringSSL's key setup for its AVX-512 AES-GCM routines: from the same
  `Pre`, it writes H^16 down to H^1 of the key at `rsi`, each shifted as
  Vale's `shift_key_1` does, to the table's 256 bytes (`VaesKernel::powers`'
  layout, which `Avx512Powers` states), and changes no other memory and no
  general register but `rax` and `r8`; its trace is a function of its two
  pointers.

- `Rind/X86_64/VaesKey.lean`: both assembly initializers produce the
  blocks of the Rust model in `VaesKeyModel.lean`. The constructor
  theorems prove `VaesKernel::low_powers` (the table's H^8 down to H^1, read
  in place) is the PCLMULQDQ `Clmul` view on both tiers, the AVX2 path
  supplies Vale's short-open table, and the AVX-512 path supplies the sixteen
  powers the by-16 path uses.

- `Rind/X86_64/VaesRound.lean`: VG's AES instruction semantics compute
  Vale's middle and final AES rounds, with agreement on all 256 S-box
  inputs checked in Lean. The byte shuffle reverses a lane and packed
  addition increments its low counter word modulo 2^32.

- `Rind/X86_64/AesGcmAvx2Asm.lean`: `enc_update_constant_time` and
  `dec_update_constant_time`, that rind's copies of BoringSSL's AVX2 AES-GCM
  update kernels, `RindIsa/X86_64/AesGcmAvx2.lean`'s `encUpdate` and
  `decUpdate`, which `admin/aes-gcm-x86/generate` writes, take the same
  branches and addresses for any two states that agree on the arguments
  `rdi`, `rsi`, `rdx`, `rcx`, `r8`, and `r9` and the stack pointer, whatever
  the key, counter block, GHASH accumulator, and data: `check` accepts each
  program, which the kernel computes. `AesGcmAvx2Reduce.lean` proves the
  two-block GHASH accumulation and final reduction shared by both tails.
  With the last two powers and no pending terms, the combined blocks
  compute GHASH over both ciphertext blocks from the supplied accumulator.
  `AesGcmAvx2Update.lean` proves the whole update.

- `Rind/X86_64/AesCbcVaesAsm.lean`: `constant_time`, that rind's AES-CBC
  decryption on VAES, `RindIsa/X86_64/AesCbcVaes.lean`'s `prog`, which
  `admin/aes-cbc-vaes` writes to `low::x86_64::aes_cbc::aes_cbc_decrypt_vaes`
  as bytes, takes the same branches and addresses for any two states that
  agree on its six arguments and the stack pointer, whatever the key
  schedule, chaining value, and data: `check` accepts the program.
  `Rind/X86_64/AesCbcVaesCorrect.lean`'s `correct` proves it meets
  `Rind.Spec.Cbc.aesDecryptInvContract`.

- `Rind/X86_64/AesGcmAvx512Asm.lean`: the same of rind's copies of
  BoringSSL's AVX-512 update kernels, `RindIsa/X86_64/AesGcmAvx512.lean`'s
  `encUpdate` and `decUpdate`, which mask their last partial vector's load
  and store: they take the same branches, addresses, and masks. `check`
  follows the opmask registers, which only `kmovq` writes, as it does the
  general registers.

- `Rind/Aarch64/Sha256HwAsm.lean`: `sha256_block_data_order_hw_correct`,
  that `low::aarch64::sha256::sha256_block_data_order_hw`, aws-lc's routine
  for the SHA-256 instructions, run from a state its `Pre` holds of (at least
  one block, a 16-byte-aligned stack pointer, reads of the blocks and `K256`
  and reads and writes of the state and the frame only, a frame that overlaps
  none of the others, and `K256` holding FIPS 180-4's constants), computes s2n-bignum's FIPS 180-4 spec,
  `sha256_hash_blocks`, of the blocks into the state, changing no memory but
  the state and the 16-byte frame below the stack pointer and no register
  AAPCS64 makes the callee save, and returning with `x29`, `x30`, and the
  stack pointer as they were; that its trace of addresses and branches is a
  function of its arguments, the stack pointer, and the table's address
  (VG's `ConstantTime`); and that some state meets its precondition. It
  replaces HOL Light's `SHA256_HW_SUBROUTINE_CORRECT`, whose conclusions it
  keeps under weaker hypotheses: the state may overlap the blocks or the
  table, and the table's address is a symbol, not an `adrp` range.

- `Rind/Aarch64/Taint.lean`: `constantTime_of_check`, that a program of
  rind's AArch64 model that `check` accepts is constant-time (VG's
  `ConstantTime`) for two states agreeing on the registers it starts from,
  the stack pointer, and the statics it names. `check` tracks which
  general-purpose registers, and whether the flags, agree between two such
  runs, finds each loop's invariant by iterating to a fixed point, treats
  memory and the vector registers as secret, and fails at an address or
  branch condition it cannot show agrees or an instruction it does not know.

- `Rind/Aarch64/GhashNeonCt.lean` proves that two completed calls to
  `RindIsa/AArch64/GhashNeon.lean`'s program take the same branches and
  access the same addresses when the three pointers, byte count, stack
  pointer and mask address agree. `admin/prove lean` matches that program
  to the emitted `gcm_ghash_neon`. BINSEC uses the theorem at the call
  and treats all 16 output bytes as secret.

- `Rind/Aarch64/ChaCha20Poly1305Asm.lean`: `seal_constant_time` and
  `open_constant_time`, that rind's copy of aws-lc's NEON ChaCha20-Poly1305
  seal and open, `RindIsa/AArch64/ChaCha20Poly1305.lean`'s `sealProg` and
  `openProg`, take the same branches and addresses for any two states that
  agree on the arguments `x0`–`x5`, the stack pointer, and the constants'
  address, whatever the key, nonce, message, and AAD: `check` accepts each
  program, which the kernel computes.

- `Rind/Aarch64/ChaCha20Poly1305Seal.lean` and `ChaCha20Poly1305Open.lean`:
  `seal_correct` and `open_correct`, that from a state `Pre` holds of, the
  programs end with RFC 8439's ciphertext or plaintext in place and the tag
  over the AAD and the ciphertext in the data block's first 16 bytes,
  memory elsewhere but the 64 bytes below the stack pointer and AAPCS64's
  callee-saved registers as they were, and that some state meets `Pre`: the
  output is the input, fewer than 2^62 bytes, the AAD fewer than 2^63, the
  data block's counter word zero, the stack pointer 16-byte aligned, and the
  regions the routine reads and writes apart as the wrappers pass them.
  `Rind/Aarch64/ChaCha20Poly1305.lean` restates them as axioms about the
  wrappers `seal_aws_lc` and `open_aws_lc`.

- `Rind/Aarch64/ChaCha20Poly1305Named.lean`, `ChaCha20Poly1305Poly.lean`,
  and `ChaCha20Poly1305Ad.lean`: parts of that proof.
  `ChaCha20Poly1305Named` restates `sealProg` and `openProg` in named
  blocks, `sealNamed` and `openNamed`, equal to them by `rfl`: Poly1305's
  multiply-and-reduce, all 31 copies; the inlined AAD hash; and ChaCha20's
  double round over one, two, or three blocks. `ChaCha20Poly1305Poly` runs
  Poly1305's block step on the model and proves it a step of RFC 8439's
  accumulator modulo `p` (`acc_step`), from `Rind/Poly1305Limbs.lean`'s
  `limbs` and `reduce`. `ChaCha20Poly1305Ad` proves the inlined AAD hash,
  `ad_ok`: from the flags of `cmp x4, #16`, `x4` bytes of AAD at `x3`,
  fewer than `2^63` and readable if any, 1 in `x15`, `r` in `(x16, x17)`,
  each word below `2^60`, and an accumulator below `5 · 2^128`
  (`Ctx.Ok`, `BInv`), it leaves the accumulator over the AAD
  zero-padded to whole blocks (`padBlocks`), changes no memory and no
  register but its scratch ones and `v20`, and its trace is a function of
  the AAD's address and length. `Rind/Aarch64/Asm.lean` holds the symbolic
  execution they share.

- `Rind/Aarch64/ChaCha20Poly1305Rounds.lean`, `ChaCha20Poly1305Block.lean`,
  `ChaCha20Poly1305Load.lean`, `ChaCha20Poly1305Stream.lean`,
  `ChaCha20Poly1305Hash.lean`, `ChaCha20Poly1305Mix.lean`,
  `ChaCha20Poly1305Finish.lean`, `ChaCha20Poly1305Tail.lean`,
  `ChaCha20Poly1305Partial.lean`, `ChaCha20Poly1305OpenTail.lean`,
  `ChaCha20Poly1305SealLoop.lean`, `ChaCha20Poly1305OpenBlocks.lean`,
  `ChaCha20Poly1305OpenLoop.lean`, and `ChaCha20Poly1305OpenMain.lean`: the
  rest of it. ChaCha20's double rounds run as lane-wise operations on four
  32-bit lanes and match RFC 8439's `innerBlock`; the blocks around them
  load the state, add it back, and turn vertical lanes into rows of the key
  stream, which `ksOf_encrypt` shows is RFC 8439's encryption; Poly1305's
  block step, interleaved with the rounds in the main loops, hashes the
  buffer from memory; and the tails and `finish` leave the last bytes and
  the tag.

- `Rind/Aarch64/AesGcm8x192Loop.lean`: `encLoop_ok` and `decLoop_ok`, one
  iteration of the main loops of aws-lc's eight-way AES-192-GCM kernels,
  `low::aarch64::aes_gcm::aesv8_gcm_8x_enc_192` and `aesv8_gcm_8x_dec_192`,
  whose bodies `RindIsa/AArch64/AesGcm8x192.lean` transcribes and
  `provenLoops` lists with their closing branches. From a state `LoopPre`
  holds of (the thirteen lane round keys at `x11`, s2n-bignum's `htable8` of the twisted GHASH key at
  `x6`, the reduction constant at `x10`, counter blocks `c` to `c + 4` in
  `v0` to `v4` and `c + 5` in `v30` reversed by words, the counter's step in
  `v31`, the eight blocks at `x0` readable and the eight at `x2` writable),
  an iteration writes to `x2` the eight blocks at `x0` XORed with Vale's
  AES-192 (`evalCipher .AES_192`) of counter blocks `c` to `c + 7`, leaves
  in `v19` SP 800-38D's GHASH, s2n-bignum's `nist_ghash`, of the eight
  blocks it started with in `v8` to `v15` from the state in `v19`, leaves
  the blocks it wrote (encrypting) or read (decrypting) in `v8` to `v15`
  and counter blocks `c + 8` to `c + 13` where it found `c` to `c + 5`,
  steps `x0` and `x2` past the blocks, sets the flags as `cmp x0, x5`, and
  changes no other memory, no other general register, and no vector
  register but `v0` to `v30`. `Rind/Aarch64/AesGcm8x192Ops.lean` proves
  what the loops' instructions compute: AESE and AESMC are Vale's rounds,
  PMULL is the carry-less product, REV64 is SP 800-38D's byte order with its
  halves swapped, REV32 and ADD on 32-bit lanes step the counter, the
  reduction is `reduceModel`'s, and GHASH by the table's powers is the
  one-reduction sum `reduceAll` (`nistGhash_reduceAll`); `aes192Cipher`
  states AES-192 in s2n-bignum's form, and `keystream_eq` restates the
  iterations' keystream as its `aes_ctr_block`. `encLoop_constant_time`
  and `decLoop_constant_time`: each main loop, run any number of times,
  takes the same branches and addresses in any two runs that agree on
  `x0`, `x2`, `x5`, `x6`, `x10`, `x11`, and the stack pointer (`LoopPub`),
  which `check` shows.

- `Rind/Aarch64/AesGcm8x192MainLoop.lean`: `encMainLoop_ok` and
  `decMainLoop_ok`, each main loop run in place from iteration 0 (`LoopInv`)
  until its compare says stop after `m + 1` iterations, within the `N`
  groups of eight blocks `LoopStatic` allows (the keys, table, and constant
  readable and outside the buffer, the buffer writable, `128 N` below
  `2^64`): the buffer's first `m + 1` groups hold their AES-192 CTR outputs
  (`memAfter`), `v19` the GHASH of every group it hashed (`accAfter`),
  and `v8`–`v15` hold the last group's ciphertext for the next GHASH step.
  `LoopInv` holds at iteration `m + 1`. The
  kernels' entry, prepretail, and tails are not yet proven, nor are the
  whole functions programs of the model: [the
  quest](/quest/m2/verified/aes-gcm-aarch64-192.md) says what remains.

- `Rind/X86_64/Taint.lean`: `constantTime_of_check`, the same check for
  rind's x86_64 model. It tracks CF apart from ZF, SF, and OF, since `dec`
  and `inc` keep CF, the stack pointer as a register, and the opmask
  registers, whose values a masked access leaks.

- `Rind/X86_64/ChaCha20Poly1305Asm.lean`: `seal_avx2_constant_time`,
  `open_avx2_constant_time`, `seal_sse_constant_time`, and
  `open_sse_constant_time`, that rind's copies of aws-lc's AVX2 and SSE4.1
  ChaCha20-Poly1305 seal and open, `RindIsa/X86_64/ChaCha20Poly1305.lean`'s
  `sealAvx2`, `openAvx2`, `sealSse`, and `openSse`, take the same branches and addresses for any
  two states that agree on the arguments `rdi`, `rsi`, `rdx`, `rcx`, `r8`,
  and `r9`, the stack pointer, and the constants' address, whatever the key,
  nonce, message, and AAD: `check` accepts each program, which the kernel
  computes. That they compute RFC 8439's seal and open, part of `OnePass`,
  is not yet proven.

- `Rind/X86_64/ChaCha20Poly1305Poly.lean`: the first part of that proof,
  Poly1305's block step. `admin/chacha20poly1305-x86/generate` names its
  parts in the programs wherever each is one run of instructions: the add
  of a block and the bit above it, from memory (`PolyHashAd.addAt o`) or,
  for the last, partial block, from `(r13, r14)` (`PolyHashAd.addTail`),
  then aws-lc's multiply-and-reduce, by `mul` (`PolyHashAd.mul`, as
  `poly_hash_ad_internal` runs it) or by `mulx` (`polyMulx`). The
  multiplies aws-lc spreads among ChaCha20's rounds stay unnamed.
  `Multiplies` is what both multiplies leave, `reduce` of the product, and
  `hash_ok` and `hashTail_ok` run a block hashed from memory and the partial
  one, by either: from an accumulator in `(r10, r11, r12)` below
  `5 · 2^128` that is `a` modulo `p`, and `r` at `rbp`, each word below
  `2^60`, they leave one below `5 · 2^128` again that is RFC 8439's next,
  `(a + m + 2^128) · r` modulo `p` for `m` the block as a number, and change
  no memory. `Rind/Poly1305Limbs.lean`'s `reduce_block` is that step as
  numbers, which the x86_64 and aarch64 proofs share.

- `Rind/X86_64/ChaCha20Poly1305Lanes.lean` and `ChaCha20Poly1305Rounds.lean`:
  the second part, ChaCha20's rounds. `generate` names the halves of a
  double round wherever the programs run them on blocks one at a time, with
  their registers as parameters: `colSse` and `diagSse` on one block's rows
  in four `xmm` registers, and `colAvx2` and `diagAvx2` on two blocks', one
  in each 128-bit lane of four `ymm` registers. It names the halves on four
  register groups (four blocks with SSE4.1, eight with AVX2, an instruction
  to each group in turn) as fixed lists, `col4Sse`, `diag4Sse`, `col4Avx2`,
  and `diag4Avx2`, where they run whole, in the seals' init rounds and the
  first round of the AVX2 seal's main loop; the main
  loops and the AVX2 512-byte tails spread Poly1305's instructions among
  theirs, so there they stay unnamed. `ChaCha20Poly1305Lanes` states the quarter round on
  four rows as VG's `paddd`, `pxor`, `pshufb`, `pslld`, and `psrld` compute
  it (`qrV`), the masks and the shift pairs rotating each 32-bit word
  (`rotV`), and proves that a half then the rows turned by `palignr`
  (`colV`, `diagV`) is RFC 8439's column or diagonal round (`colV_rows`,
  `diagV_rows`). `ChaCha20Poly1305Rounds` runs each half once on VG's model,
  for any five distinct registers (`colSse_eq` to `diagAvx2_eq`), so a block
  of rounds runs by rewriting with them, and proves the short paths' loops,
  ten double rounds on three blocks with SSE4.1 and on four or six with
  AVX2, as seal and open take their first 128, 192, and 320 bytes
  (`upTo128Rounds_loop`, `upTo192Rounds_loop`, `upTo320Rounds_loop`): each
  leaves `innerBlock^[10]` of every block in its rows (`rows_*_iter`) and
  changes no other vector register but the scratch, no general-purpose
  register but `r10`, and no memory (`vec_*_iter`, `frame_iter`). They assume the
  constants' `pshufb` masks readable at their addresses (`Masks`,
  `MasksY`), which the whole program's proof will discharge from the static.

- `Rind/X86_64/ChaCha20Poly1305Rounds4.lean`: the halves on four register
  groups. Every register holds a row, so the last group's third row goes to
  the frame at `rbp+80` (SSE4.1) or `rbp+128` (AVX2) while `xmm8` holds a
  mask or a rotation's scratch. `col4Sse_eq` to `diag4Avx2_eq` run each
  once: each group's rows become `colV` or `diagV` of theirs (`quad`), the
  slot holds that third row before it is turned, and nothing else changes
  but, with AVX2, every vector register's bits above 255, which clear; they
  assume the slot aligned, writable, and apart from the masks (`Spill`,
  `SpillY`). A store's state is named (`withMem`) and pushed under the
  register writes, so a run's terms grow linearly with its length, and the
  AVX2 halves run in pieces (the spill, two `stepY` halves of the quarter
  round, and `tailY`'s reload and turns), since the kernel ran out of memory
  checking either in one run. `initRoundsSse_loop` and `initRoundsAvx2_loop`
  are the seals' init rounds, ten double rounds on four and eight blocks,
  which leave `innerBlock^[10]` of every block in its rows (`rows_*_iter`),
  and change no general-purpose register but `r10`, no static, and no memory
  but the slot (`frame_*_iter`).

### The AVX-IFMA re-encoding

On CPUs with AVX-IFMA and no AVX-512, rind runs VG's AVX-512 IFMA X25519
exchange and Ed25519 verification as `admin/avx-ifma` re-encodes them with
VEX, in `low::x86_64::avx_ifma`. `verified-garbage/AvxIfma/` proves the
exchange meets VG's `exchangeContract`, its functional and constant-time
parts, from VG's theorem of its own code:

- `Progs.lean` writes the code rind runs as `Prog`s of VG's model: the
  ladder's loop with its body re-encoded by the converter's plan
  (`Plan.lean`, which `admin/avx-ifma` writes), in a 96-byte frame that
  saves the registers the three accumulators VEX cannot name displace, and
  that nothing zeroes once it is freed.
  Ed25519 verification needs no renaming, so its `Prog` is VG's.
- `Check.lean` is a checker over VG's code and the re-encoding, run by the
  kernel's `decide` (`Exchange.lean`'s `chkAll_ok`), whose abstract state
  says where each of VG's vector registers lives in the re-encoding, and
  which bytes of the freed frame still hold the re-encoding's saves; `Sim.lean`
  proves that code it accepts simulates VG's, step for step, with a trace
  determined by VG's (`TR.det`). After the loop no instruction reads those
  bytes: VG's model faults on any access outside the regions it tracks, which
  the checker keeps clear of them, the inversion's call writes its return
  address over the frame's top 8 bytes, and every later frame, such as the
  closing scrub's, lies above the rest. So the two runs end alike but for
  the vector registers and those bytes, which the contract does not read.
- `Exchange.lean`'s `exchange_verified` composes them: from VG's `Verified`
  of its exchange with 24 bytes of stack, the re-encoded exchange meets the
  same contract with 120. `Axioms.lean` pins it to Lean's standard axioms.

`admin/prove vg` builds it, and `admin/vg-bytes --vex-progs` checks each
function of `low::x86_64::avx_ifma` is the text `vg-print x86_64-vex`
prints of those `Prog`s, byte for byte, with `vpmadd52luq` and
`vpmadd52huq` encoded with VEX, whose model the cosimulation checks on the
CPU. `Rind/X86_64/AvxIfmaCurve25519.lean` restates the theorem, and VG's of
its verification, for the wrappers in `low::x86_64::curve25519_avx_ifma`.

## curve25519-dalek's proofs

[Beneficial AI Foundation](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork)
(BAIF) proves curve25519-dalek's serial backends in Lean, through Charon and
Aeneas as here, in its fork of the crate. Its theorems have no `sorry` and
rest on Lean's axioms and three of BAIF's own, which model the `alloc`,
`subtle`, and `zeroize` functions dalek calls. rind runs that backend on
armv7, and `Rind/Armv7/Dalek.lean` restates BAIF's theorems about the
functions armv7's X25519 and Ed25519 call, as axioms about the translation's
opaque declarations of them: `MontgomeryPoint::mul_clamped` and
`mul_base_clamped`; `CompressedEdwardsY::decompress`, and `EdwardsPoint`'s
`compress`, negation, `mul_base`, and `vartime_double_scalar_mul_basepoint`;
and `Scalar`'s `from_bytes_mod_order`, `from_bytes_mod_order_wide`,
`from_canonical_bytes`, multiplication, and addition. The translation leaves
`EdwardsPoint` opaque too, and two opaque declarations stand for BAIF's
definitions the theorems state it in, the point it represents and its
coordinates' invariant, so rind's proofs only pass points between dalek's
functions. `curve25519-dalek/` holds the spec modules those statements name,
`ForHumans/Specs/X25519.lean`, `ForHumans/Specs/Edwards.lean`,
`Proofs/Curve25519/X25519.lean`, whose ladder `Rind/Spec.lean`'s
`rfcx25519`, the X25519 spec on every target, is defined from, and the
modules of BAIF's they import, which `admin/import-dalek` copies byte for
byte at the commit it pins, with the fork's license; `lakefile.toml`
requires BAIF's elliptic-curve library at the revision that commit pins, from
rind's fork in `elliptic-curve/`, which builds it on Aeneas's Mathlib.
`Rind/DalekEdwards.lean` proves, with no axiom, that BAIF's group of Edwards
points is `Rind/Ed25519Group.lean`'s, and that its encoding and lenient
decoding are `Rind/Ed25519.lean`'s on the encodings rind passes it.

BAIF's theorems are about its translation of the fork's source, and rind
builds the crates.io release, so `admin/prove dalek`, which `admin/prove
lean` runs, checks that the two are the same code. It translates the release
as BAIF's `scripts/aeneas-translate.sh` translates the fork: with the Aeneas
release BAIF pins, the flake's `aeneas-dalek`, BAIF's translation patches,
Charon options, and four configurations, and the features rind's manifest
asks of dalek, which must be the ones BAIF builds with. `admin/dalek-closure`
then fails unless every definition the restated functions reach in the
configuration armv7 builds, 32-bit with precomputed tables, has BAIF's text,
or a pair of texts `admin/dalek-closure`'s `REVIEWED` pins by their SHA-256
once someone has read them and found them to be one function. A patch
that does not apply to the release is reported and skipped, so a
definition it would have changed fails that comparison if the roots reach it.
One patch writes the code of the ladder's `mul_bits_be` and `bits_le` into
their caller, so the comparison reads BAIF's copy: `admin/prove`'s
`dalek_copied` names them, and their source must be the fork's. The
filename and SHA-256 of every translation patch are pinned alongside
`dalek_copied`. A patch change requires reviewing what the roots reach
before updating those pins.

## What is proven

X25519 on x86_64 and aarch64, from the agreement API's `PrivateKey` to
s2n-bignum's routines, on x86_64 CPUs with AVX-512 IFMA to
pyca/verified-garbage's, and agreement on those with AVX-IFMA alone to rind's
re-encoding of VG's ladder, in `Rind/X86_64/X25519.lean`, which `admin/prove`
also writes for aarch64:

- `x25519_generate`: the key's scalar is the 32 drawn bytes, read
  little-endian, it holds its public key, and a failed draw is refused;
- `x25519_from_scalar`: a loaded key's scalar is the 32 given bytes, read
  little-endian, it holds its public key, and any other length is refused;
- `x25519_public_key`: the public key a key holds is the 32 little-endian
  bytes of `cpuX25519Base o scalar`;
- `x25519_agree`: a peer key that is not 32 bytes is refused, so is an
  all-zero result, and otherwise the secret is the 32 little-endian bytes of
  `cpuX25519 o (scalar, u)`, for the peer's bytes `u` read little-endian;
- `x25519_shared_secret`: the secret's bytes are those.

`cpuX25519 o` is `rind.spec.rfcx25519` for every dispatch path covered by
the proofs. The x86_64 IFMA axioms `vg_x25519_base_spec` and
`vg_x25519_exchange_spec` state VG's byte-oriented spec, which
`vgX25519_eq_rfcx25519` proves equal to the numeric one. The s2n-bignum
axioms use the [HOL Light definition equivalence](#trust-base).
`cpuX25519Base o` fixes the peer coordinate to 9.
On x86_64 the agreement theorems take `CurveIfmaLadder o`, which for
`o = none` also takes the AVX-IFMA check's result: a CPU with AVX-IFMA alone
runs VG's ladder re-encoded by `admin/avx-ifma`, and its theorems rest on
`avx_ifma_x25519_spec`, which `Rind/X86_64/AvxIfmaCurve25519.lean` restates
from rind's proof that the re-encoding meets VG's contract
([below](#the-avx-ifma-re-encoding)). Key generation and loading take
`CurveIfma o`, since both base-point routines have proofs. On aarch64
`CurveIfmaLadder o` is `CurveIfma o` alone.

On armv7, `admin/prove` writes the same five theorems from
`Rind/X86_64/X25519.lean` over `Rind/Armv7/Curve25519.lean`'s dispatch and
`NeonCheck o`. The shared secret runs on BoringSSL's NEON ladder when the
CPU has NEON and on curve25519-dalek's serial 32-bit backend otherwise.
The public key runs on dalek on every CPU. `dalekX25519_eq_rfcx25519`
relates the spec of `dalek_mul_base_clamped_spec` and
`dalek_mul_clamped_spec` to the common result.
`ladder_neon_spec` uses the HOL Light definition equivalence.

P-256 ECDH on x86_64 and aarch64, from the same `PrivateKey` to s2n-bignum's
routines, in `Rind/X86_64/P256Agree.lean` and `Rind/X86_64/P256.lean`, which
`admin/prove` also writes for aarch64. Key generation multiplies the
generator as each target's `Rind/<Arch>/P256Base.lean` states it: aarch64 by
s2n-bignum's `p256_scalarmulbase`, and x86_64 by rind's Booth driver, which
selects each table row's point by rind's Rust select and adds it by aws-lc's
mixed addition, `ecp_nistz256_point_add_affine` or its BMI2 and ADX form,
which rind proves in HOL Light:

- `p256_generate`: the key's scalar is the first of up to 64 draws whose
  bytes, read big-endian, are in [1, n), it holds its public key, and the key
  is refused if a draw fails before one is, or none is;
- `p256_from_scalar`: a loaded key's scalar is the 32 given bytes, read
  big-endian, refused unless they are 32 bytes and in [1, n), and it holds
  its public key;
- `p256_from_pkcs8`, `p256_from_sec1`: a key loaded from PKCS#8 or SEC 1 is
  refused unless `Rind/Der/Keys.lean`'s `decodeSec1Pkcs8` or `decodeSec1`
  decodes it, below, and then unless the private key it holds, read
  big-endian at any length, is in [1, n) and the public key it may hold is
  the scalar's, X9.62 uncompressed, compressed, or hybrid (`ecLoadDer`, in
  `Rind/X86_64/KeyLoad.lean`); otherwise the key's scalar is that private
  key, and it holds its public key;
- `p256_public_key`: the public key a key holds is the X9.62 uncompressed
  encoding of the scalar times G;
- `p256_agree`: a peer key is refused unless it is a 65-byte uncompressed
  point whose coordinates are below p and on the curve, and otherwise the
  secret is the 32 big-endian bytes of the x-coordinate of the scalar times
  that point, or a fault unless that is a finite point on the curve;
- `p256_shared_secret`: the secret's bytes are those.

Every P-256 theorem, ECDSA's below included, covers pyca/verified-garbage's
P-256 too, which rind takes on x86_64 with BMI2, ADX, AVX, and AVX2 and for
verification on every aarch64 CPU. For aarch64 key derivation, ECDH, and
signing's nonce point, Cortex-A72 and Cortex-A76 use the narrow s2n-bignum
routines. Their upstream routine proofs stand, while rind's end-to-end Lean
models use the `_alt` schedules. Each theorem assumes `RunsP256`, that VG's checks return
(on x86_64 they read no input; on aarch64 Linux the key-derivation and ECDH
checks read `MIDR_EL1` and, once, sysfs), and proves both what rind's own code and what VG's routine
computes, the latter from `Rind/<Arch>/VgP256.lean`'s axioms, which restate
VG's theorems, and `Rind/VgP256.lean`, which proves VG's spec of P-256 is
the one stated here. `p256_agree` takes a scalar below n, as every key
`p256_generate`, `p256_from_scalar`, `p256_from_pkcs8`, and `p256_from_sec1`
make has, since VG's ECDH refuses any other.

`p256Pow` is HOL Light's `group_pow p256_group`, defined as HOL Light does
once for the NIST curves in `Rind/Spec.lean`, and `Rind/NistGroup.lean`
proves it is multiplication in Mathlib's group of points on such a curve. `Rind/P256Multiples.lean` proves G's order n: the kernel
computes (n - 1)·G by doubling and adding, checking each step's coordinates
against the group law, and finds -G, and `Rind/N256Prime.lean` proves n
prime. So a scalar in [1, n) times G is a finite point. `p256_order` gives
every finite point order n too, by `Rind/NistOrder.lean`'s count of the
curve's points, but `p256_agree` does not yet use it to rule out its fault
case for the peer's point.

P-256 ECDSA with SHA-256 and fixed-length signatures on x86_64 and aarch64,
from the signature API's `ecdsa::KeyPair` and `ecdsa::PublicKey` to s2n-bignum's
routines, in `Rind/X86_64/P256Signature.lean` over
`Rind/X86_64/P256Ecdsa.lean`, which `admin/prove` also writes for aarch64,
over each target's generator multiplication, as for ECDH, and its check of a
key pair's public key, `Rind/<Arch>/P256KeyCheck.lean`: aarch64 compares it
with the key's own encoding, and x86_64 compares an uncompressed one's point
with the generator multiplication's Jacobian result, without encoding it:

- `p256_ecdsa_generate`: the key pair's scalar is in [1, n), it holds the
  public key below, and generation is refused only if the system source's
  draws fail;
- `p256_ecdsa_from_scalar_and_public_key`: a scalar that is not 32 bytes
  is refused, so is one outside [1, n), and so is a public key that is neither
  X9.62 encoding, uncompressed, compressed, or hybrid, of the scalar times G, and
  otherwise the key pair's scalar is the scalar, and it holds the public key
  below;
- `p256_ecdsa_from_pkcs8`, `p256_ecdsa_from_sec1`: a key pair loaded from
  PKCS#8 or SEC 1 is refused as `p256_from_pkcs8`'s key is, and otherwise
  its scalar is the private key the DER holds, and it holds the public key
  below;
- `p256_ecdsa_sign`: a signature signing returns is 64 bytes, the big-endian
  r and s of the ECDSA signature of the message's SHA-256 under the scalar,
  for some nonce in [1, n), neither zero, and signing is refused only if the
  nonce's random input cannot be drawn;
- `p256_ecdsa_key_pair_public_key`: the public key's bytes are the X9.62
  uncompressed encoding of the scalar times G;
- `p256_ecdsa_public_key_new` (in `Rind/X86_64/EcdsaPublicKey.lean`): a
  public key is refused unless it is a 65-byte uncompressed point whose
  coordinates are below p and on the curve, a compressed point SEC 1's
  decompression takes (`OprfP256.decompress`), or a hybrid point whose prefix
  agrees with its y's parity and whose uncompressed form is such a point
  (`P256.sec1Outcome`), and otherwise its `verify` accepts exactly the
  signatures ECDSA verifies with that point: 64 bytes, r and s in [1, n), and the x-coordinate of
  e/s·G + r/s·Q, a finite point, equal to r mod n;
- `p256_ecdsa_key_pair_verify`: a key pair's public key verifies the same
  way, with its point the scalar times G;
- `p256_ecdsa_public_key_new_asn1` (in `Rind/X86_64/EcdsaPublicKey.lean`): a
  public key for `P256_SHA256_ASN1` is refused the same way, and otherwise
  its `verify` accepts exactly DER's `Ecdsa-Sig-Value` of an r and s ECDSA verifies with that point, each
  INTEGER in its fewest bytes (`derSig`).

DER signatures' decoding, `high::ecdsa::der_to_fixed` and the `high::asn1`
parser below it, is the same Rust on every target, generic over no curve, so
`admin/prove` translates it once, into `Rind/Der/{Types,Funs}.lean`, which
each target's `TypesExternal.lean` imports and `FunsExternal.lean` links as
its own `der_to_fixed`. `Rind/Der/EcdsaSig.lean` proves `der_to_fixed_correct`:
with `fixed` two halves of L ≤ 16000 bytes, it accepts exactly `derSig r s`
for r and s below 256^L, a SEQUENCE of two INTEGERs, each length definite and
in its fewest bytes, each INTEGER nonnegative and in its fewest bytes, with
nothing after, and writes r and s big-endian into the halves; any other input
it refuses. A total-correctness statement, it also shows the decoding never
panics; the translation has no loop or recursion, so its work is a fixed
number of slice operations, none longer than the input. `der_verifies_iff` turns that into the verdict
above for any check, such as ECDSA's, that holds only of r and s that fit L
bytes. The ASN.1 encoder, which signing's `fixed_to_asn1` runs, and its
`Debug` impls are opaque in that translation, and `Rind/Der/FunsExternal.lean`
takes `low::ct::into_public` at `bool`, the identity, since Aeneas writes the
`==` passed to it as a `Prop`.

DER key containers' decoding is translated there too: `sec1::decode` and
`decode_pkcs8`, which load EC keys from SEC 1 and PKCS#8,
`rsa::pkcs1_components` and `spki_components`, which read an RSA public key
from PKCS#1 and `SubjectPublicKeyInfo`, each target's `FunsExternal.lean`
linking them, with the curve OIDs `Rind/Der/Oid.lean` evaluates, and
`rsa::private_components` and `pkcs8_private_components`, which read an RSA
private key's integers from PKCS#1 and PKCS#8 for `SigningKey::from_pkcs1_der`
and `from_pkcs8_der`, both of which x86_64's translation reaches, its
`FunsExternal.lean` linking them. The two ML-DSA targets also link
`ml_dsa::decode_pkcs8` and `decode_spki` for RFC 9881 private and public keys.
`Rind/Der/Keys.lean` states each as a pure reader over the input
(`decodeSec1`, `decodeSec1Pkcs8`, `pkcs1Components`, `spkiComponents`,
`privateComponents`, `pkcs8PrivateComponents`, `decodeMlDsa`, `decodeSpki`) with a total-correctness spec
(`sec1_decode_spec`, `sec1_decode_pkcs8_spec`, `pkcs1_components_spec`,
`spki_components_spec`, `private_components_spec`,
`pkcs8_private_components_spec`, `ml_dsa_decode_pkcs8_spec`, `ml_dsa_decode_spki_spec`), so no input panics or
diverges, and its work is a fixed number of steps over the input, the only
loops `ObjectId::is_one_of`'s over the algorithms its caller names and
`Integer::into_usize`'s over at most a usize's bytes. It then states DER of
each container as an encoder and proves that whatever the readers accept is
that encoding of the container they parse, whose fields hold what they return
(`decodeSec1_der`, `decodeSec1Pkcs8_der`, `pkcs1Components_der`,
`readSpki_der`, `decodeSpki_der`, `privateComponents_der`, `pkcs8PrivateComponents_der`, `decodeMlDsa_der`):
minimal lengths and INTEGERs, no trailing octets at any
level, a BIT STRING with no unused bits, an empty NULL, and the algorithm,
its parameters, and the curve compared whole. A PKCS#8 document's
`attributes`, which rind skips as aws-lc does, are opaque octets under their
checked tag and length. One EC key still has several such containers, since
SEC 1's curve and public key are optional and PKCS#8 adds `attributes`.

`ecdsaP256Sign` and `ecdsaP256Verifies` in `Rind/Spec.lean` are FIPS 186-5's,
over `p256Pow` and `p256Add`. `Rind/P256Multiples.lean` proves, from
`Rind/NistGroup.lean`'s group, the laws by which the twin multiplication's
windowed sum is e/s·G + r/s·Q, and `Rind/N256Prime.lean` that n is prime, so
every nonzero scalar has an inverse. The sum also needs Q's order n. A key
pair's Q is its scalar times G, whose order follows from G's. A parsed public
key's is any point on the curve, whose order n is `p256_order`, HOL Light's
`P256_GROUP_ELEMENT_ORDER`: Mathlib has no Hasse bound to count the curve's
points, so `Rind/NistOrder.lean` counts them elementarily. Each x gives at
most two points, so the group has at most 2p + 1 < 3n; n divides its order,
as G has order n; and an order of 2n would give a point of order 2 by Cauchy,
whose x would be a root of x³ - 3x + b mod p, which the kernel checks has
none. So the order is n, a prime. The message's
SHA-256 is FIPS 180-4's (`sha256E`), through the SHA-256 proof below, so
signing and verification take its `Sha256Blocks` and messages of at most
`maxInput` bytes. Signing draws nonces until r and s are both
nonzero, with no bound, so `p256_ecdsa_sign` says what a returned signature
is, not that one returns. The nonces come from RFC 6979's HMAC-DRBG, hedged
with 16 bytes from the system source. Randomness is outside the functional
spec, so the `Rfc6979` wrapper is opaque, and the theorems assume `Drbg`: it
seeds and draws without panicking, and a draw never fails.
They also assume `Fills`, that the system source returns, and `Held`, that
the entry guard holds. A verifying key's lock-free caches of P to 15P and 17P
to 31P, and a signing key's of its encoded public key, are
`Rind/ReuseCache.lean`'s hand model, and the theorems over a key take that
its caches own what the key's own builds return (`Caches`, in `VKey`, and
`SigningKeyOf`), which each loader proves of the key it makes and a clone
keeps (`vk_clone_spec`). x86_64's key check stores the encoding it checked
through another build, and `Rind/X86_64/P256KeyKeep.lean` proves that
encoding is the one the key's own build returns, so the store keeps the
invariant (`key_check_keeps`).

P-384 ECDH's agreement on x86_64 and aarch64, from the same `PrivateKey` to
s2n-bignum's routines, in `Rind/X86_64/P384.lean`, which `admin/prove` also
writes for aarch64:

- `p384_agree`: a peer key is refused unless it is a 97-byte uncompressed
  point whose coordinates are below p and on the curve, and otherwise the
  secret is the 48 big-endian bytes of the x-coordinate of the scalar times
  that point, or a fault unless that is a finite point on the curve;
- `p384_shared_secret`: the secret's bytes are those.

P-521 ECDH's agreement on x86_64 and aarch64, from the same `PrivateKey` to
s2n-bignum's routines, in `Rind/X86_64/P521.lean`, which `admin/prove` also
writes for aarch64, over s2n-bignum's `p521_jscalarmul` and
`Rind/<Arch>/NistKeys.lean`'s conversion of its Jacobian result to affine
coordinates:

- `p521_agree`: a peer key is refused unless it is a 133-byte uncompressed
  point whose coordinates are below p and on the curve, and otherwise the
  secret is the 66 big-endian bytes of the x-coordinate of the scalar times
  that point, or a fault unless that is a finite point on the curve;
- `p521_shared_secret`: the secret's bytes are those.

P-521's key generation on x86_64 and aarch64, in `Rind/X86_64/P521Keygen.lean`
and, from PKCS#8 and SEC 1, `Rind/X86_64/P521KeyLoad.lean`, which
`admin/prove` also writes for aarch64:

- `p521_generate`: the key's scalar is the leftmost 521 bits of the first of
  up to 64 66-byte draws from the system source that, so read, are in [1, n),
  as RFC 6979's `bits2int` reads them, and generation is refused if a draw
  fails first or none is;
- `p521_from_scalar`: a scalar that is not 66 bytes is refused, so is one
  outside [1, n), and otherwise the key's scalar is the scalar;
- `p521_from_pkcs8`, `p521_from_sec1`: P-256's, at P-521;
- `p521_public_key`: a key's public key is the X9.62 uncompressed encoding of
  its scalar times G.

rind computes P-521's k·G with its own comb in Rust, P-384's layout: 105
Booth-recoded 5-bit windows added from 27 tables of 1 to 16 times 2^(20j)·G,
with five doublings between the four teeth, by s2n-bignum's `p521_jmixadd`
and `p521_jdouble` on reduced Jacobian coordinates. `Rind/P521Comb.lean`
proves the windows' digits sum to the scalar and that no mixed addition meets
the equal points `p521_jmixadd` excludes, for a scalar below n: the top
window's digit is at most 2, so an equal accumulator would need a scalar of
2^522 - n. `Rind/X86_64/P521Table.lean` has the kernel check the translated
tables against G. The draws are modelled in `Rind/X86_64/P521Dispatch.lean`,
above the translated `PrivateKey::from_draw`, which keeps a draw's leftmost
521 bits, and the table lookup is rind's AVX2, SSE2, or NEON select, which
each target's `Rind/<Arch>/P521Select.lean` states under `Runs`.

P-521 ECDSA with SHA-512 and fixed-length signatures on x86_64 and aarch64,
from the signature API's `ecdsa::KeyPair` and `ecdsa::PublicKey` to
s2n-bignum's routines, in `Rind/X86_64/P521Signature.lean` over
`Rind/X86_64/P521Ecdsa.lean`, which `admin/prove` also writes for aarch64,
over the comb above for k·G and each target's `Rind/<Arch>/P521KeyCheck.lean`:
P-521 has no uncompressed fast path either. The theorems are P-384's, with
66-byte scalars, 133-byte points, 132-byte signatures, and the message's
SHA-512 (`sha512E`), whose 64 bytes ECDSA reads whole:
`p521_ecdsa_generate`, `p521_ecdsa_from_scalar_and_public_key`,
`p521_ecdsa_from_pkcs8`, `p521_ecdsa_from_sec1`, `p521_ecdsa_sign`,
`p521_ecdsa_key_pair_public_key`,
`p521_ecdsa_from_uncompressed`, `p521_ecdsa_key_pair_verify`, and
`p521_ecdsa_from_uncompressed_asn1`, which
`Rind/X86_64/EcdsaPublicKey.lean`'s `p521_ecdsa_public_key_new` and
`p521_ecdsa_public_key_new_asn1` extend to every point form over
`P521.decompress`, SEC 1's decompression, whose root is the right side to
the 2^519 that `FieldElement::sqrt_candidate`'s 519 squarings compute.
`ecdsaP521Sign` and `ecdsaP521Verifies` in
`Rind/Nist.lean` are `Rind/Spec.lean`'s FIPS 186-5 ECDSA at P-521's p, n, and
G. Verification's twin multiplication, `JacobianPoint::public_twin_multiply`,
reads a 522-digit width-5 NAF of e/s, whose multiples of G come from the
comb's first table, and a width-5 or, once a key's cache of 17Q to 31Q is
built, width-6 NAF of r/s over Q's odd multiples, which `p521_jadd` and
`JacobianPoint::public_batch_as_affine` build; `Rind/P521Multiples.lean`
proves every finite point on the curve has order n, so those multiples are
distinct and finite. The proof works in Mathlib's group of points, where the
sum is e/s·G + r/s·Q, and each term is added by `public_add_affine`, which
`Rind/X86_64/P521Msm.lean` proves for any points. The theorems assume
`Drbg`, `Fills`, and `Held`, and keys whose caches own their builds, as at
P-256.

P-384's key generation on x86_64 and aarch64, in `Rind/X86_64/P384Keygen.lean`,
which `admin/prove` also writes for aarch64, as P-256's is on aarch64:

- `p384_generate`: the key's scalar is the first of up to 64 draws from the
  system source whose bytes, read big-endian, are in [1, n), and generation is
  refused if a draw fails first or none is;
- `p384_from_scalar`: a scalar that is not 48 bytes is refused, so is one
  outside [1, n), and otherwise the key's scalar is the scalar;
- `p384_from_pkcs8`, `p384_from_sec1`: P-256's, at P-384;
- `p384_public_key`: a key's public key is the X9.62 uncompressed encoding of
  its scalar times G.

P-384 ECDSA with SHA-384 and fixed-length signatures on x86_64 and aarch64,
from the signature API's `ecdsa::KeyPair` and `ecdsa::PublicKey` to
s2n-bignum's routines, in `Rind/X86_64/P384Signature.lean` over
`Rind/X86_64/P384Ecdsa.lean`, which `admin/prove` also writes for aarch64,
over the comb above for k·G and each target's `Rind/<Arch>/P384KeyCheck.lean`,
which reads its own translation of the public-key check: P-384 has no
uncompressed fast path, so both targets compare a given public key with the
key's own encoding. The theorems are P-256's, with 48-byte scalars, 97-byte
points, 96-byte signatures, and the message's SHA-384 (`sha384E`), through
the SHA-384 proof below, so signing and verification take its `RunsSha512`:
`p384_ecdsa_generate`, `p384_ecdsa_from_scalar_and_public_key`,
`p384_ecdsa_from_pkcs8`, `p384_ecdsa_from_sec1`, `p384_ecdsa_sign`, `p384_ecdsa_key_pair_public_key`,
`p384_ecdsa_from_uncompressed`, `p384_ecdsa_key_pair_verify`, and
`p384_ecdsa_from_uncompressed_asn1`, which
`Rind/X86_64/EcdsaPublicKey.lean`'s `p384_ecdsa_public_key_new` and
`p384_ecdsa_public_key_new_asn1` extend to every point form, as P-256's do.
`ecdsaP384Sign` and `ecdsaP384Verifies` in `Rind/Nist.lean` are
`Rind/Spec.lean`'s FIPS 186-5 ECDSA at P-384's p, n, and G. Verification's
twin multiplication reads a 385-digit width-5 NAF of e/s, whose multiples of G
come from the comb's first table, and of r/s over Q's odd multiples, which a
key caches, and `Rind/P384Multiples.lean` proves the laws by which its sum is
e/s·G + r/s·Q and that every finite point on the curve has order n
(`p384_order`). Verification adds each term by s2n-bignum's
`p384_montjmixadd` first and compares y's only when the sum's z is zero, which
rind's HOL Light lemma above proves equal or opposite points leave, and the
theorems assume `Drbg`, `Fills`, and `Held`, and keys whose caches own their
builds, as at P-256.

Where pyca/verified-garbage's checks pass, P-384 runs VG's routines: its
`d·G` for key generation and each signature's k·G, on every x86_64 and
aarch64 CPU, and its ECDSA verification, on x86_64 with BMI2 and ADX and on
aarch64 until a key's multiples are ready. `Rind/<Arch>/VgP384.lean` restates
their theorems as axioms, and the P-384 theorems assume only `RunsP384`, that
the checks return, so cover rind's code and VG's alike. VG's contracts state
SEC 1 and FIPS 186-5 over its own transcription, which `Rind/VgNist.lean`
proves rind's for any of its curves that `Matches` one of rind's NIST curves,
and `Rind/VgP384.lean` proves P-384 does, as `Rind/VgP256.lean` does P-256.
`raw_ecdsa_verify` calls rind's twin multiplication from one function,
`rind_ecdsa_verify`, so the proof is one on both targets though only aarch64
reads the multiples' cache to choose.

rind computes k·G with its own comb in Rust, aws-lc's layout: 77 Booth-recoded
5-bit windows added from 20 tables of 1 to 16 times 2^(20j)·G, with five
doublings between the four teeth. `Rind/P384Comb.lean` proves the windows'
digits sum to the scalar and that no mixed addition meets the equal points
s2n-bignum's `p384_montjmixadd` excludes, for a scalar below n, and
`Rind/X86_64/P384Table.lean` has the kernel check the translated tables
against G. The draws are modelled in `Rind/X86_64/P384Dispatch.lean`, as
P-256's are. The table lookup is rind's AVX2, SSE2, or NEON select, below,
which each target's `Rind/<Arch>/P384Select.lean` states under `Runs`.

`p384Pow` is HOL Light's `group_pow p384_group`, whose group law
`Rind/Spec.lean` defines once for the NIST curves, and `Rind/NistGroup.lean`
proves it is multiplication in Mathlib's group of points on such a curve. `Rind/P384Group.lean` proves p and n prime,
by Pratt certificates that `Rind/Pratt.lean` checks, and G's order n.

The comb's constant-time row select, `bignum_aff_point_select_p384`, on
x86_64 with P-256's and P-521's in `Rind/X86_64/PointSelect.lean`, and on
aarch64 in `Rind/Aarch64/PointSelect.lean`, over the lemmas both share in
`Rind/RowSelect.lean`:

- `bignum_aff_point_select_p256_spec`, `_p384_spec`, `_p521_spec`: the select
  returns row `index` of a table of 8-, 12-, or 18-word affine points,
  counting from 1, or zeros for an index of 0 or past the last row, on
  x86_64's AVX2 and SSE2 paths and aarch64's NEON one (P-384's alone), for a
  table of fewer than 2^32 rows;
- `bignum_aff_point_select_p384_rows16`: the same on P-384's 16-row comb
  tables, as P-384's key generation takes it.

On x86_64 they assume `RunsSelect`: `HaveAvx2::check` returns, as `Runs`
assumes of `HaveBmi2Adx::check`. aarch64's select assumes nothing.

ChaCha20 QUIC header protection on x86_64, aarch64, armv7, and the portable
backend, from `HeaderProtectionKey` to HACL*'s rounds, in
`Rind/X86_64/ChaCha20.lean`, which `admin/prove` also writes for the others:

- `chacha20_new`: a key that is not 32 bytes is refused, and otherwise the
  key holds its bytes;
- `chacha20_mask`: the mask is RFC 9001's, the first five bytes of RFC 8439's
  keystream block for the key, with the sample's first four bytes as the
  little-endian block counter and the rest as the nonce.

HACL*'s rounds are Rust, so they are translated and proven with the rest, and
no axiom stands in for HACL*'s proof of them. `chacha20_mask` assumes only
`RunsChaCha20`, that the entry guard admits it, which each target's `Runs`
implies.

On armv7 with the crypto extension, and with NEON but not the crypto
extension, `Rind/Armv7/AesModes.lean` proves `mid::aes::Aes` key expansion
and block encryption against FIPS 197, and AES QUIC header protection
against the first five bytes of the encrypted sample. It proves that
`low::arm::aes_ctr::apply` increments the low 32 bits in big-endian order,
including wrap and a partial final block, over either tier's counter mode
(`ctr_blocks_spec` takes it as `Ctr32Is`, NEON's from `Rind/Armv7/AesGcm.lean`'s
`neon_ctr32_vale`), and that `low::arm::aes_cbc` encrypts whole blocks in
place using SP 800-38A's chaining, NEON's through `NeonKey::cbc_encrypt`'s
translated loop over `vpaes_encrypt` (`neon_cbc_encrypt_vale`). CBC
decryption is proven on the crypto extension alone, whose schedule comes
from `AesHwDecKey::new`: NEON's `vpaes_set_decrypt_key`,
`vpaes_decrypt_key_to_bsaes`, `vpaes_decrypt`, and `bsaes_cbc_encrypt` have
no proof yet. The encryption-key constructor theorems assume `RunsAesAsm`,
that the entry guard passes and the CPU checks find the crypto extension, or
else NEON, while `mode_dec_key_new` still assumes the crypto extension, and
the CBC theorems require the buffer's byte length to fit in the target's
32-bit address space.

The bitsliced AES armv7 runs with neither NEON nor the crypto extension,
`low/generic/aes_nohw.rs` in 32-bit words, is proven from the key to the
block: `new_schedule_spec` in `Rind/Armv7/AesNohwKey.lean` proves that
`NohwKey::new` and `NohwKey::schedule` turn a 16-, 24-, or 32-byte key into a
schedule holding Vale's `key_to_round_keys_LE` of its words, and
`schedule_encrypt_block` that such a schedule's `encrypt_block` is Vale's
`aes_encrypt_LE` under that key. Under them, `setup_key_128_spec`,
`setup_key_192_spec`, and `setup_key_256_spec` state each key expansion
against `Rind/Aes.lean`'s round key recurrences, a step of the schedule at a
time in compact words (`rot_step`, `sub_step`, and AES-192's `step192_a` and
`step192_b`), and `encrypt_block_spec` in `Rind/Armv7/AesNohwBlock.lean`
proves that `Schedule::encrypt_block` is `cipherRounds`, Vale's `eval_cipher`
for the schedule's number of rounds, on the round keys the schedule holds, and
`encrypt_batch_spec` the same of both blocks of a batch.
`Rind/Armv7/AesNohw.lean` proves the S-box circuit, `AesNohwRound.lean`
`ShiftRows`, `MixColumns`, and `AddRoundKey`, and `AesNohwBatch.lean` the
compact form and the transpose, each at every bit position by `bv_decide`, as
`AesNohwKey.lean` proves each key schedule step at every byte,
against the FIPS 197 functions Vale's spec names: `sbox` and `mixColumns` are
irreducible definitions rather than opaque ones, so these proofs alone unfold
them, through `sbox_eq` and `mixColumns_eq`, and `Rind/AesSbox.lean` has the
kernel check the S-box table against a decision tree on its input's bits.

AES-GCM on that tier, `mid/portable/aes_gcm.rs`'s `Portable`, is proven from
the key to the API. `Rind/Armv7/AesNohwCtr.lean` proves that `ctr32` XORs in
GCTR's keystream from the counter block it is handed (`ctr32_spec`,
`aes_key_ctr32_spec`), and `Rind/Armv7/GhashNohw.lean` that `ghash_nohw.rs`'s
32-bit Karatsuba multiply and reduction fold blocks into GHASH, against
`Rind/Gf128.lean`, and `Rind/Armv7/GhashNeon.lean` that NEON's `NeonTable`
does, over the HOL Light proofs of its routines, as `Rind/Armv7/AesHw.lean`
and `Rind/Armv7/GhashV8.lean` restate those of the crypto extension's AES and
GHASH. `Rind/Armv7/AesGcm.lean` proves `Parts::tagged`, which
encrypt and decrypt share, for any `Parts` whose table hashes, whose
`encrypt_block` is AES, and whose `ctr` is GCTR (`PartsFor`, `tagged_spec`),
`portable_partsFor` that `Portable` is one, and `arm_partsFor` that any
`Arm` is whose block key encrypts and counts as AES and whose table hashes,
`hw_partsFor` that the crypto extension's is, over `Rind/Armv7/AesHw.lean`'s
and `Rind/Armv7/GhashV8.lean`'s restatements of its AES and GHASH proofs, and
`neon_partsFor` that NEON's is, over `Rind/Armv7/AesNeon.lean`'s of the vpaes
and bsaes proofs and `Rind/Armv7/GhashNeon.lean`'s of NEON GHASH's. Under `RunsAesGcm`, that the entry guard passes and the CPU checks
return, `aes_gcm_new_spec` keys the crypto extension's `Arm`, NEON's, or
`Portable`, whichever they pick, with the key's words. On any
`GcmReady` key, one whose tier's `Parts` are `PartsFor`,
`aes_gcm_encrypt_spec`, `aes_gcm_decrypt_spec`, `aes_gcm_encrypt_any_spec`,
and `aes_gcm_decrypt_any_spec` state `AesGcm`'s API against Vale's
`gcm_encrypt_LE` and `gcm_decrypt_LE` under x86_64's names, refusing the
lengths x86_64's refuse with `WrongLength`, so
`Rind/Armv7/AesGcmApi.lean` and `Rind/Armv7/GcmKey.lean`, which
`admin/prove` writes from x86_64's, prove the AEAD API's `Key` and
`aead::gcm::Key` above them, over `Rind/Armv7/AeadDispatch.lean`, x86_64's
model. The tag check rests on
`Rind/Armv7/CtEqual.lean`, which derives the compares' statements from the
axioms `Rind/Armv7/Generated/HolLight.lean` generates from their HOL Light
proofs; `#bv_axioms` in
`Rind/Armv7/Axioms.lean` admits only those, the crypto extension's, NEON's,
and `bv_decide`'s. Those theorems give armv7's AES-GCM rows their ✓ in
`benchmarks/verified.toml`, whose rubric asks for functional correctness. The
crypto extension's and NEON's AES and GHASH routines also have HOL Light
proofs of secret-independent traces, but the Rust ports of aws-lc's
constant-time AES and integer GHASH that CPUs without NEON run have no
constant-time proof: `admin/ctgrind`'s no-NEON armv7 run checks them, and
`admin/ct-vartime` scans the armv7 release build.

Theorems that run an entry guard assume `Runs`: rind's CPU-feature checks
pass, which no input affects. `Rind/<Arch>/P256Table.lean` proves that each
target's generator table holds the multiples of G its generator
multiplication reads, on aarch64 those s2n-bignum's proof of
`p256_scalarmulbase` assumes, and `Rind/<Arch>/P256Base.lean` that its first
row holds G to 32G, which ECDSA verification's twin multiplication reads, so
no theorem assumes anything of the tables.
On x86_64, `Rind/X86_64/P256Base.lean` proves that `base_multiply`, rind's
port of aws-lc's Booth-recoded generator multiplication, computes k·G for k
below n (`base_multiply_spec`, and `jac_base_multiply_spec` before its affine
conversion): `Rind/P256Booth.lean` proves the recoded digits sum to k and that
no addition doubles, and `Rind/X86_64/P256Table.lean` that its 37-row table
holds j·2⁷ⁱ·G. Its table select is rind's Rust, which
`Rind/X86_64/PointSelect.lean` proves on both the AVX2 and SSE2 paths, under
`RunsSelect`, that `HaveAvx2::check` returns, which `Runs` includes. aws-lc's
mixed addition, both its mulq and its BMI2 and ADX routines, is proven in
HOL Light of the object code rind's Linux build emits, in
`proofs/hol-light/x86_64/ecp_nistz256_point_add_affine.ml` and
`ecp_nistz256_point_add_affinex.ml`, which `p256_point_add_affine_spec` in
`Rind/X86_64/S2nBignum.lean` restates. The proofs reuse s2n-bignum's
`p256_montjmixadd` field algebra and also cover the two infinities the
driver starts from.
`Rind/<Arch>/Axioms.lean` checks the axioms each theorem rests on.

SHA-1 and SHA-256's padding and finalization, and HMAC's keyed states over
any hash, on x86_64 and aarch64, in `Rind/X86_64/{Blockwise,Sha,Hmac}.lean`,
against FIPS 180-4 and RFC 2104 as `Rind/HashSpec.lean` transliterates them:

- `sha256_hash`, `sha1_hash`: a message's digest, one-shot, and
  `sha256_hashSpec`, `sha1_hashSpec`: every method of each `Hash` impl,
  streaming included;
- `hmac_key_new_spec`, `hmac_sign_spec`, `hmac_start_spec`,
  `hmac_update_spec`, `hmac_finish_spec`: `HmacKey` and `Hmac` over any hash
  meeting `HashSpec`, and `hmac_sha256_sign`, `hmac_sha1_sign` over SHA-256
  and SHA-1.

Below rind's padding, these theorems take `Sha1Blocks` or `Sha256Blocks` as
a hypothesis, in each target's own `Rind/<Arch>/ShaBlocks.lean`. No proof
covers a SHA-1 block function rind runs outside armv7, or SHA-256's on x86_64 without the
SHA extensions or AVX2, so there each states that every such routine computes
FIPS 180-4's block function, x86_64's SHA extensions' routine for SHA-1's
padded last blocks pads as FIPS 180-4 does, and that rind's checks pass.
`Rind/X86_64/Sha256Shaext.lean` derives `sha256_compress_blocks_shaext_spec`
and `finish_padded_spec` from the generated SHA-extension axioms and proves that
the finish's padding, `padded` and `ended`, gives FIPS 180-4's last blocks.
`Rind/X86_64/ShaBlocks.lean` derives `sha256_compress_blocks_avx2_spec`
from the generated axiom for OpenSSL's AVX2 routine.
On aarch64, `Sha256Blocks` states only that the CPU has the crypto extension
and rind's checks pass. `Rind/Aarch64/Sha256Hw.lean` proves
`sha256_block_data_order_hw_spec` from the generated wrapper axiom, and
`Rind/S2nSha256.lean` proves s2n-bignum's spec FIPS 180-4's block function.
`Rind/<Arch>/HashAxioms.lean` checks the axioms each theorem rests on: those
for SHA-256 on x86_64 and aarch64. Armv7 reuses the SHA-1 and SHA-256 padding
and `Hash` proofs in `Rind/Armv7/Sha.lean`, over its own `ShaBlocks.lean`,
where `Sha1Blocks` and `Sha256Blocks` state only rind's checks.
`Rind/Armv7/Axioms.lean` checks each hash's three assembly restatements.
An input is at most `maxInput`
(2^61 - 1) bytes, under FIPS 180-4's 2^64-bit limit. `Rind/HashSpecTest.lean`
checks the transliterations against FIPS 180-4's, RFC 1321's, RFC 4231's,
RFC 5869's, and RFC 6070's vectors.

MD5, on every target, in `Rind/X86_64/Md5.lean`, against RFC 1321 as
`Rind/HashSpec.lean` transliterates it. rind computes MD5 only in portable
Rust, `low::generic::md5` below `mid::md5`, so each target's translation
proves the same code with no hypothesis about a block function:

- `md5_compress_blocks_spec`: the block function computes RFC 1321's
  compression of each whole block in turn. Each step is one of four
  functions the unrolled rounds call with the working variables renamed, so
  one lemma covers each round's sixteen steps. Their sum passes through
  `hide`, an empty `asm!` barrier `Rind/Hide.lean` models as the identity;
- `md5_digest_api_spec`, `md5_context_spec`: `digest::digest` and
  `digest::Context` over `digest::legacy::MD5`, padding included, for any
  input length, as RFC 1321 keeps the length's low 64 bits. `RunsMd5`
  assumes only the entry checks, as no dispatch picks a routine.

SLH-DSA's SHA2 sets use two multi-way SHA-256 compression kernels. Each
theorem gives FIPS 180-4's `rind.spec.sha256.compress` independently for
every 64-byte input block and its eight chaining words.

- `Rind/Aarch64/Sha256x4.lean`'s `sha256x4.block_spec` covers
  `low.aarch64.sha256x8.block`, which
  interleaves the four NEON SHA-256 instruction streams. It proves the
  four-word schedule update and the four rounds of each instruction pair.
- `Rind/X86_64/Sha256x8.lean`'s `sha256x8.compress_spec` covers
  `low.x86_64.sha256x8.compress`,
  which transposes eight states and message blocks into AVX2 lanes, runs the
  circular schedule and rounds, then transposes the updated states back.
  Its lane permutation, byte shuffle, and majority lemmas use `bv_decide`.

Both proofs state their contracts in Aeneas's array and slice types for the
kernel entry points. The opaque bodies use hand models whose Rust quotes
`admin/prove` checks and SIMD intrinsic models checked against the CPU.
The AVX2 model calls Aeneas's translation of the Rust arithmetic helpers.
`Rind/<Arch>/Axioms.lean` pins each theorem's axioms.
The padding and the callers that select and group lanes are SLH-DSA's
multilane glue, which the SLH-DSA proofs below cover.

The APIs above them, on x86_64 and aarch64, over SHA-1 and SHA-256 and, where
they take an HMAC algorithm, SHA-384 and SHA-512, against RFC 2104, RFC 5869,
and RFC 8018 as `Rind/HashSpec.lean` transliterates them:

- `digest_spec`, `digest_ctx_new_spec`, `digest_ctx_update_spec`,
  `digest_ctx_finish_spec` (`Rind/X86_64/DigestApi.lean`): `digest::digest`
  and `digest::Context` over SHA-1 and SHA-256;
- `key_new_spec`, `sign_spec`, `verify_spec`, `context_with_key_spec`,
  `context_update_spec'`, `context_sign_spec` (`Rind/X86_64/HmacApi.lean`):
  `hmac::Key`, `sign`, `verify`, and `Context`, also on armv7 over SHA-1 and
  SHA-256 alone (its generated `Rind/Armv7/HmacApi.lean`);
- `kdf.salt_extract_spec`, `kdf.prk_fill_spec`, `kdf.hkdf_fill`,
  `kdf.prk_new_fill` (`Rind/X86_64/Hkdf.lean`): HKDF's extract and expand,
  and expand from a PRK loaded from bytes;
- `kdf.derive_spec`, `kdf.verify_spec` (`Rind/X86_64/Pbkdf2.lean`): PBKDF2's
  `Secret::derive` and `Secret::verify` on rind's loop;
- `kdf.secret_new_spec`, `kdf.secret_derive_spec`, `kdf.secret_verify_spec`
  (`Rind/Aarch64/Pbkdf2Vg.lean`, aarch64 only): `Secret::new`, which keys
  pyca/verified-garbage's routine through `mid::pbkdf2_vg`, keeping HMAC's
  key, the secret or its hash past a block, or rind's loop, proven to key the
  secret on whichever it picks but not that it picks by the CPU's
  instructions, and assuming the opaque crypto-extension check returns,
  whatever it finds; and `Secret::derive` and `Secret::verify` on either,
  from `Rind/Aarch64/VgPbkdf2.lean`'s axioms. VG's branch also takes the
  iteration count to be positive, which its `NonZeroU32` holds and the
  translation forgets, and that `low::zeroise` returns. Only aarch64 translates `mid::pbkdf2_vg`; the other targets'
  second pass leaves it opaque, as no CPU of theirs runs it.

HKDF's `From<Okm>` conversions, each filling the key's length of HKDF-Expand
into a zeroed buffer and keying it, in `Rind/X86_64/Hkdf.lean`,
`Rind/X86_64/HkdfAes.lean`, and `Rind/X86_64/HkdfAead.lean` on both targets:

- `hmac_key_from_spec`, `prk_from_spec`: the `hmac::Key` and `Prk` are keyed
  under the algorithm with the `tag_len` bytes of HKDF-Expand;
- `header_key_from_spec`: ChaCha20 header protection holds the 32 bytes of
  HKDF-Expand, through `header_new_spec` over `chacha20_new`;
- `aead_key_from_spec`: an AES-128-GCM, AES-192-GCM, or AES-256-GCM key holds AES-GCM for
  the `4 * nk` bytes of HKDF-Expand, under `RunsAesGcm`, through
  `aead_key_new_spec` over `aes_gcm_new`; aarch64's `RunsAesGcm` takes the
  key's algorithm and holds for AES-192 only on cores without SHA3, since
  cores with it run aws-lc's eight-way kernels, of which only the main loops
  are proven;
- `aead_key_from_chacha20_poly1305_spec`: a ChaCha20-Poly1305 key holds the
  32 bytes of HKDF-Expand, through `aead_key_new_chacha20_poly1305_spec` over
  `chacha20_poly1305_new`;
- `aes_header_key_from_spec`: AES-128 or AES-256 header protection holds
  FIPS 197's round keys for the `4 * nk` bytes of HKDF-Expand, under
  `RunsAesHw`, through `aes_header_new_spec` over `aes_header_new`.

`Rind/X86_64/Kdf/FunsExternal.lean`'s `new` wrappers turn a model's refusal into the panic its `expect` makes, so
each conversion panics exactly where its `expect` does.

HPKE's key schedule (RFC 9180), in `Rind/X86_64/Hpke.lean` on x86_64 and
aarch64 (`admin/prove` writes the aarch64 file), against `Rind/HpkeSpec.lean`,
RFC 9180's labeled functions transliterated over HKDF's spec, with its
known-answer tests from RFC 9180's A.1.1 in `Rind/HpkeSpecTest.lean`. The
second pass translates `high::hpke`'s key schedule beside HKDF, with
`high::agreement` and the AEAD opaque below it. Every caller-supplied input is
taken to be at most 2^56 bytes, below the hashes' 2^61-byte limit:

- `kdf.shared_secret_dh_spec`, `kdf.shared_secret_kem_spec`:
  `SharedSecret::dh` is DHKEM's `ExtractAndExpand(dh, enc || pk_rm)` under
  the KEM's suite ID, and `SharedSecret::kem` holds a post-quantum KEM's
  shared secret as it is;
- `kdf.exporter_schedule_spec`: export-only base mode's `KeySchedule` yields
  the exporter of `exporter_secret`;
- `kdf.schedule_spec`: base mode's `KeySchedule` yields the AEAD key of the
  suite's `Nk` bytes, the 12-byte `base_nonce`, sequence number zero, and the
  exporter of `exporter_secret`. `HpkeAead.key_spec` applies the key setup
  proofs in `HkdfAead.lean` for AES-128-GCM and AES-256-GCM under
  `RunsAesGcm`, and for ChaCha20-Poly1305. The resulting key satisfies
  `KeyReady` or `ChaChaKeyHolds` for those exact bytes;
- `kdf.exporter_export_spec`: `Exporter::export` computes
  RFC 9180's `LabeledExpand(exporter_secret, "sec", exporter_context, L)`,
  and refuses an `L` over `255 * Nh`.

`SetupBaseS`/`SetupBaseR`, seal and open, sequence-number overflow, the
post-quantum KEMs' SHAKE256 derivation, and `DeriveKeyPair` remain unproven
(`quest/m1/hpke.md`).

`hmac::Key` and `Context` reach each hash through function pointers, which
`Rind/X86_64/HmacDispatch.lean` models. HKDF and PBKDF2 call that model, so
`admin/prove` translates `high::hkdf` and `high::pbkdf2` in a second pass,
into `Rind/<Arch>/Kdf/{Types,Funs}.lean`, with the first pass's items and the
HMAC model opaque below it; `Rind/X86_64/HkdfExpand.lean` models
`Prk::expand_into`, whose slice of borrowed slices Aeneas cannot translate.
The theorems over an HMAC algorithm assume `RunsHmac`: `Sha1Blocks` for SHA-1,
`Sha256Blocks` for SHA-256, and `RunsSha512` for SHA-384 and SHA-512, so `Rind/<Arch>/Axioms.lean`
checks their axioms.
`benchmarks/verified.toml` gives HMAC-SHA384, HMAC-SHA512, HKDF-SHA384, and
HKDF-SHA512 the ✓ on exactly the CPUs and operating systems where it gives
SHA-512 its own, which are where `RunsSha512` holds, as defined with SHA-512's
theorems below. Their theorems are the generic ones over every HMAC algorithm,
where SHA-384 and SHA-512 select `RunsSha512`, so `Rind/<Arch>/Axioms.lean`'s
`#print axioms` lists the axioms of every hash's routines at once, SHA-256's
included, and the SHA-384 and SHA-512 cases use only SHA-512's.
`hmac::verify` and `Secret::verify` compare through `low::generic::ct_equal`,
which `Rind/X86_64/CtEqual.lean` proves returns whether its inputs are equal,
from axioms restating the HOL Light proofs of the `asm!` compares below it.

Argon2id's reference selection and memory traversal on x86_64 and aarch64
are in `Rind/Argon2/`. `admin/prove` checks that both targets give the same
extraction of the cost constructor, index arithmetic, and `Geometry::fill`,
byte for byte but for the wrapping of `def` headers, once each target's
kernel type takes the one name `low.Argon2Kernel`.
`Indexing.lean` proves the rounded lane geometry, the reciprocal lane
reduction for every 32-bit word, and the reference column for the rank in
RFC 9106 §3.4.2. `Caller.lean` proves that the extracted selection returns
the RFC's lane and column for an arbitrary 64-bit address word, and that
both reads then lie inside the initialized prefixes `Memory.lean` defines
and differ from the destination. The proofs cover the forced first-slice
lane and the reciprocal that wraps to zero for one lane.

`FunsExternal.lean` models the memory wrapper, whose `MaybeUninit`
reservations and raw-pointer reads Aeneas cannot translate, as a count of
set blocks per lane, with each assertion failing the model as it panics the
Rust; `admin/prove` checks its quote, which also holds `argon2id`'s
allocation and its call of `Geometry::fill`. The compression kernel and the seed
hash never panic there, and their values are opaque, and its prefetch
hint, which reads nothing the traversal sees, is a no-op. `Traversal.lean`
proves, by induction over the translated seed loop and the pass, slice,
lockstep group, segment-index, and group-lane loops, that the memory's
counters equal those prefixes before every compression, so every
`Argon2Memory::compress`, `block`, and `push` the traversal makes meets its
assertions: both inputs of each compression are set and neither is its
destination. Each prefetch's reference is picked as a compression's is, so
it never panics either.
`traversal_spec`, stated in `TraversalSpec.lean`'s `Legal` and `Holds`,
which `admin/audit-scope` lists as trusted, starts from every cost
`Params::new` accepts, which
`params_new_legal` and `recommended_legal` show covers both recommended
costs, and from the zero counters `Argon2Memory::new` returns, and ends with
every block of every lane set.

`mid::argon2::tests::reference_area_matches_rfc9106` checks the Rust selection
against independently enumerated reference areas and simulates the prefix
lengths on small legal matrices. The Argon2id known-answer tests exercise the
Rust traversal and memory wrapper together.

`Rind/Xmd/Model.lean` quotes the shared hash-to-curve expansion and its
three SHA-2 implementations. `Rind/Xmd/Refinement.lean` proves that the
model's streaming updates and chunk writes give the RFC 9380 result in
`Rind/Xmd/Rfc.lean`. The per-target `Xmd.lean` applies that result to
the translated SHA-256, SHA-384, and SHA-512 contexts on x86_64 and aarch64,
under their SHA block routine and framed input length preconditions.
The spec tests check Appendix K, including the long DST, and the P-384
field values from Appendix J.

On both targets, `NistSuites` composes the expansion with the two big-endian
reductions, signed SWU maps, and complete addition for P-256, P-384 and P-521.
`NistKeys` connects each resulting point to its public-key limbs and the error
returned at infinity. `NistScalars` proves the reduction modulo each group order.
`Ristretto255` checks the RFC 9496 codec, equality, MAP, uniform derivation,
addition and fixed-base multiplication. `RistrettoHash` connects the OPRF
group and scalar derivations to SHA-512 XMD. `RistrettoRadix` and `RistrettoMul`
verify signed-window recoding and variable-base multiplication. When x86_64
selects the AVX2 kernel, its signed-digit multiplication contract is an
assumed hypothesis (OPRF/VRF/ristretto255 are scheduled for removal by
[remove-niche-protocols](/quest/m0/slim-down/remove-niche-protocols.md)).

`vrf_split_proof` in `Rind/X86_64/Vrf.lean` verifies the byte split used by
both ECVRF ciphersuites. It accepts exactly `ptLen + 16 + 32` bytes and
returns the `Gamma`, challenge, and response encodings in wire order.
`vrf_edwards_response` and `vrf_p256_response` prove the response decoders
accept exactly integers below the corresponding group order, in each suite's
byte order. `vrf_edwards_challenge` proves that the 16-byte Edwards25519
challenge decodes to its little-endian integer. `admin/prove` checks these
theorems against the x86_64 and aarch64 translations.
[RFC 9381 §5.4.4](https://www.rfc-editor.org/rfc/rfc9381#section-5.4.4)

ECVRF-EDWARDS25519-SHA512-TAI is proven end to end on both targets, against
`Rind/Vrf.lean`'s statement of RFC 9381 section 5 in `Rind.Ed25519`'s group.
`Rind/X86_64/VrfEdwards.lean`, which `admin/prove` also writes for aarch64,
proves `KeyPair::from_seed`, `PublicKey::new` (it accepts exactly the keys
section 5.4.5's `ECVRF_validate_key` does, through `Rind/Ed25519Torsion.lean`'s
proof that libsodium's small-order list is the 8-torsion), encode-to-curve's
try-and-increment, `prove` (its proof is `ECVRF_prove`'s, and its output
`ECVRF_proof_to_hash` of that proof), and `verify` (its output is
`ECVRF_verify`'s, and it fails exactly where that does).
`Rind/X86_64/Edwards25519Point.lean` proves the `mid::edwards25519` point
operations they call, and `Rind/Iter.lean` the iterator adapters the Rust uses
(`find_map` over a counter, and an array's `into_iter`). On x86_64, `prove`
takes `MulAvx2`, the AVX2 multiplication's contract that `RistrettoMul` also
takes, and `verify` takes Ed25519 verification's `MsmRuns`.

ECVRF-P256-SHA256-TAI is proven end to end on both targets.
`Rind/X86_64/VrfP256.lean`, which `admin/prove` also writes for aarch64, states
RFC 9381 section 5 in Mathlib's group of P-256's points, beside
`OprfP256.lean`, whose group and encoding theorems it builds on. It proves
`KeyPair::from_seed`, `PublicKey::new` (it accepts exactly the 33-byte strings
that decompress to a point, which is all section 5.4.5's `ECVRF_validate_key`
asks of a cofactor-1 curve), encode-to-curve's try-and-increment, `prove` (its
proof is `ECVRF_prove`'s, and its output `ECVRF_proof_to_hash` of that proof),
and `verify` (its output is `ECVRF_verify`'s, and it fails exactly where that
does, a `U` or `V` at infinity included, which section 5.5's
`point_to_string` hashes as SEC 1's one-byte 0x00 rather than the suite's 33
bytes). The nonce
is RFC 6979's: `Rind/Rfc6979.lean` states SP 800-90A's HMAC_DRBG over any PRF
and RFC 6979 section 3.2's candidates. `hmac_drbg::State` holds the key and
value. ECVRF's `State::generate` computes the candidates; ECDSA's opaque
`Rfc6979` wrapper reorders that loop, deferring the closing update to the next
draw.
`prove` and the nonce are proven correct whenever they return, as RFC 6979's
retry has no bound.
[RFC 9381 §5](https://www.rfc-editor.org/rfc/rfc9381#section-5)
[RFC 6979 §3.2](https://www.rfc-editor.org/rfc/rfc6979#section-3.2)

OPRF and VOPRF are proven over any group meeting `Rind/X86_64/OprfGroup.lean`'s
`Lawful` contract, against `Rind/Oprf.lean`'s statement of RFC 9497: key
derivation, blinding, evaluation, finalization, batch decoding, composite
weights, and the DLEQ proof's generation and verification.
`Rind/X86_64/OprfRistretto.lean`, `OprfP256.lean`, and `OprfP384.lean`, which
`admin/prove` also writes for aarch64, show that ristretto255-SHA512,
P256-SHA256, and P384-SHA384 meet the contract, the NIST suites in Mathlib's
groups of the curves' points, so their public APIs are proven end to end: the
OPRF's `ServerKey::derive`, `blind_evaluate`, `evaluate`, `Blind::new`, and
`Blind::finalize`, and the VOPRF's `ServerKey::derive`, `blind_evaluate`,
`evaluate`, `PublicKey::new`, `Blind::new`, `finalize_batch`, and `finalize`.
The scalars they draw come from each suite's `random_from`, which takes its
source as an argument, so its theorem holds for any source, threading the
source's state through up to 64 draws: `OprfGroup.lean`'s `FirstDraw` says
it returns the first draw in range, a failed fill's error, or `RngFailed`
once 64 draws are refused. The public theorems draw from the system source,
assuming its `getrandom::fill` returns, and state `Sampled`, which
`FirstDraw` then implies: `RngFailed` or the result for some scalar in
range. The translation's system source gives the same draw from every state,
so those theorems cannot show a refused draw followed by one in range;
`random_from`'s theorem covers that for any source. On x86_64, ristretto255's suite
takes `MulAvx2` and `MsmRuns`. P521-SHA512 is unproven (OPRF is scheduled for
removal by [remove-niche-protocols](/quest/m0/slim-down/remove-niche-protocols.md)).
[RFC 9497](https://www.rfc-editor.org/rfc/rfc9497)

FROST is proven over any group meeting `Rind/X86_64/FrostGroup.lean`'s `Lawful`
contract, against `Rind/Frost.lean`'s statement of RFC 9591, which takes the
dealer's coefficients and the nonces' random bytes as arguments: Appendix C's
trusted dealer and VSS verification, section 5.1's commitment, the binding
factors and group commitment of sections 4.4 and 4.5, section 5.2's signing,
section 5.3's aggregation, section 5.4's share verification, and Appendix B's
verification. `Rind/X86_64/FrostApi.lean` proves the public API over the
contract, with `Rind/FrostSort.lean`'s model of the sort of a signing
package's commitments. `Rind/X86_64/FrostP256.lean`, `FrostRistretto.lean`, and
`FrostEd25519.lean`, which `admin/prove` also writes for aarch64, show that
P256-SHA256, ristretto255-SHA512, and Ed25519-SHA512 meet it, in Mathlib's
group of P-256's points and edwards25519's subgroup of order L, so each
suite's `SigningPackage::new`, `SigningNonces::sign`,
`SigningPackage::verify_share`, `SigningPackage::aggregate`,
`PublicKey::new`, `VssCommitment::new`, `SigningShare::from_scalar`, and
`PublicKey::verify` are proven, as are `Commitments::new` and
`SignatureShare::new`, which decode a peer's commitments and signature share
into the `ComRep` and `SigShareRep` forms that `SigningPackage::new`,
`verify_share`, and `aggregate` take, and the dealer and nonce commitment
(`deal_with`, `commit_with`) that `deal` and `SigningNonces::commit` run on
the randomness they draw. Ed25519-SHA512's `PublicKey::verify` is RFC 8032's
verification, by which section 6.1 has this suite's signatures verified, on
CPUs without AVX-512 IFMA or AVX-IFMA (`NoCurveIfma`, `NoAvxIfma`). On x86_64,
the ristretto255 suite's signing and verification proofs take `MsmRuns`, and
the Ed25519 suite's also `MulAvx2`.
The wire decoders, `PublicKey::new`, `VssCommitment::new`,
`Commitments::new`, and `SignatureShare::new`, are proven over
`FrostGroup.lean`'s `DecodeLawful`, the part of `Lawful` that decoding needs,
and `SigningShare::from_scalar` over `VssLawful`, which adds what Appendix
C.2's `vss_verify` needs, so none of them takes a hashing hypothesis
(`Sha256Blocks`, `RunsSha512`). The decoders take `Runs`, ristretto255's also
that the entry is held, and on x86_64 Ed25519's also `MulAvx2`, since its
decoder checks a point's order by multiplying it; on x86_64 `from_scalar`
also takes `MsmRuns` for ristretto255 and Ed25519, whose VSS check sums the
commitment's terms. Dropping a premise is a statement about the proof, not a
run on a CPU without those extensions.
[RFC 9591](https://www.rfc-editor.org/rfc/rfc9591)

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
writes for aarch64, models them for P-256 with SHA-256 and P-384 with
SHA-384, each with fixed-length signatures, and verification with DER ones, over `Rind/X86_64/SignatureBuffer.lean`'s model of
`Buffer::write`, whose closure returns a borrow of its argument.

SHA-384, SHA-512, and SHA-512/256, from the digest API to aws-lc's block
routine, in `Rind/X86_64/Sha512.lean`, which `admin/prove` also writes for
aarch64:

- `sha512_family_digest`: `digest`'s bytes are the hash of the message;
- `sha512_family_context`: a `Context` given the message in any chunks, then
  finished, returns its hash, for messages under 2^64 bytes.

The hash is cryptol-specs' FIPS 180-4 SHA-512, in `Rind/Sha2.lean`, with its
block compression `processBlock_Common` transliterated from FIPS 180-4 and
checked by `Rind/Sha2Test.lean` against its examples. Each theorem assumes
`RunsSha512`: on x86_64 that rind picks aws-lc's AVX routine, on an Intel CPU
with AVX but without the feature set below, or OpenSSL's AVX2 routine, on a
CPU with AVX2, BMI1, BMI2, POPCNT, and SSSE3,
whose proof is rind's HOL Light proof above. From its generated axiom
`Rind/X86_64/AwsLc.lean` proves `sha512_block_data_order_avx2_spec`.
On aarch64 `RunsSha512` requires only that rind's checks pass,
as both routines there have proofs: aws-lc-verification's of aws-lc's
scalar routine, which assumes 8-byte-aligned input, so rind copies input
that is not, a block at a time, to an aligned block on the stack, and
`Rind/Aarch64/AwsLc.lean` restates the proof as the axiom
`compress_aligned_spec`, about a wrapper only aligned input reaches, and
proves both paths over a hand model of the address check, which Aeneas
cannot translate, that covers either answer; and pyca/verified-garbage's Lean proof of its routine for
the SHA-512 instructions, which `Rind/Aarch64/VgSha512.lean` restates as the
axiom `vg_sha512_compress_sha512_spec`. For the HOL Light proof,
`Rind/S2nSha512.lean` proves s2n-bignum's spec `Rind/Sha2.lean`'s, and for
VG's, `Rind/VgPbkdf2.lean` proves VG's spec `Rind/Sha2.lean`'s. The
digest API reaches each hash through function pointers too, which
`Rind/X86_64/DigestDispatch.lean` models, and `Rind/X86_64/DigestAlgorithm.lean`
models the `Algorithm` statics that hold them, and `Digest`, whose
`&'static Algorithm` Aeneas cannot end a borrow of `Digest` across.

SHA3-256, SHA3-384, and SHA3-512, and the generic SHAKE sponges ML-KEM and
ML-DSA use, from rind's Rust sponge to s2n-bignum's Keccak-f routines, or on
the portable backend to its own Keccak-f, in `Rind/X86_64/Sha3.lean`, which
`admin/prove` also writes for aarch64 and the portable backend. The four-way
Keccak proof covers the permutation AVX2 ML-KEM-768 key generation shares
across its lanes, and `Rind/X86_64/MlKemKeygenRow.lean` how it schedules the
lanes' inputs.

- `sha3_family_digest`: `digest`'s bytes are the hash of the message;
- `sha3_family_context`: a `Context` given the message in any chunks, then
  finished, returns its hash;
- `sha3Family_fips202`: those hashes are FIPS 202's SHA3-256, SHA3-384, and
  SHA3-512;
- `sponge_absorb_spec`, `sponge_finish_spec`, `squeezing_squeeze_spec`: a
  `Sponge` absorbs any message in any pieces, and once finished, each
  `squeeze` writes FIPS 202's sponge on it from the next whole rate block,
  skipping what the last call left of its block, as ML-KEM's J (SHAKE256)
  and its matrix sampling's tail draw;
- `shake128x4_new_spec`, `shake128x4_squeeze_spec`: `SqueezingSponge4xShake128`
  writes the first 504 bytes of SHAKE128 on each of four 34-byte inputs, and
  returns the sponges to squeeze the rest;
- `shake256_batch_spec`: `shake256_batch` writes the first 128 bytes of
  SHAKE256 on each of its 33-byte inputs, four at a time;
- `shake_new_spec`, `shake_read_spec`: a `Shake` reader on a `Sponge` that
  has absorbed a message fills each `read`'s output with the next bytes of
  SHAKE on it, as ML-DSA's H (SHAKE256) and SampleInBall;
- `shake8x_new_spec`, `shake8x_squeeze_spec`: `Shake8x` absorbs one to eight
  inputs shorter than a block, and each `squeeze` writes each lane's next
  whole blocks of SHAKE on its input, as ML-DSA's ExpandA (SHAKE128),
  ExpandS, and ExpandMask (SHAKE256), and ML-KEM-512's noise (SHAKE256).

The sponge is `Rind/Sha3.lean`'s, over bytes, which `sha3_256_eq` and its
siblings, `shake128_eq` and `shake256_eq`, prove FIPS 202's as SymCrypt's
Lean spec (`Rind/SymCrypt/Sha3.lean`, MIT) states it. Keccak-f is
s2n-bignum's `keccak 24` on lanes, the spec its routines' theorems state,
which `Rind/Keccak.lean` proves SymCrypt's KECCAK-f[1600].
`Rind/<Arch>/KeccakDispatch.lean` proves what rind's dispatch to the one-,
two-, four-, and eight-state routines computes, from those theorems and, on
x86_64 with AVX-512, from `Rind/X86_64/Keccak8Avx512.lean`'s proof of rind's
own eight-way Keccak-f, which `Shake8x` and ML-KEM's samplers run. That proof
is over `Rind/X86_64/Simd.lean`'s models of the AVX-512 intrinsics the kernel
calls and `Rind/X86_64/FunsExternal.lean`'s hand model of `set_row`, its one
store through a pointer: each round of its 25 vectors is `keccakRound` on
each state's lanes, by unfolding both, and its transposes transpose. Each
theorem assumes `RunsSha3`: rind's entry guard and CPU checks pass.

SLH-DSA's SHAKE sets hash many inputs of under a rate at once, each given in
parts. `Rind/X86_64/Shake4xAvx2.lean` proves rind's four-way AVX2 SHAKE256,
`low::x86_64::sha3_keccak4x_avx2::shake256`, and its AVX-512 VL copy, and
`Rind/X86_64/Shake8Avx512.lean` its eight-way one-block SHAKE256,
`sha3_keccak8_f1600::shake256`, around the eight-way permutation above:

- `keccak4x.shake256_spec`, `keccak4x.shake256_vl_spec`, `keccak8.shake256_spec`:
  given parts that agree in length across the inputs, whole 8-byte words,
  under SHAKE256's 136-byte rate in all, and FIPS 202's round constants, each
  output is the first 32 bytes of SHAKE256 on its input's parts in turn.

`absorb` and `part` write each input's words to its lane of the rate's
vectors, by broadcast, 4x4 transpose, or one at a time; the padding follows
them; each four-way round is `keccakRound` on each state, by unfolding both,
and the VL round is the AVX2 one, since their rotations agree; and the
transposes and stores give each state's first four lanes as bytes. These are
over `Rind/X86_64/Simd.lean`'s models and `Rind/X86_64/FunsExternal.lean`'s
hand models of the four-way kernel's `shared`, a pointer compare modelled as
equality and an opaque test of the address, and its `row` and `store`, a
32-byte load and store. No theorem assumes `RunsSha3`: the kernels' callers
pick them by CPU feature.

SLH-DSA is proven against `Rind/SlhDsa.lean`'s transliteration of FIPS 205
for every parameter set of its table 2 (`P ∈ all`): the SHA2 and SHAKE sets
at each security category, small and fast. Each proof is written once, in the
`Rind/X86_64/SlhDsa*.lean` files below, and `admin/prove` writes aarch64's
copy of each, since both targets translate every function they cover alike;
only the multilane glue, `SlhDsaGlue.lean`, is each target's own. The
signature API's theorems:

- `api_verify_spec` (`SlhDsaApi.lean`): `rind::slh_dsa::PublicKey::verify` is
  `slh_verify` (algorithm 24) with the empty context, over `verify_spec`:
  `mid::slhdsa::verify` is `slh_verify_internal` (algorithm 20) of the prefix
  and message, refusing a public key or signature of another length.
- `api_sign_spec` (`SlhDsaSign.lean`): `KeyPair::sign` is the hedged
  `slh_sign` (algorithm 22) with the empty context, `addrnd` the `n` bytes
  the system random source draws, and refuses a failed draw, over
  `key_pair_sign_internal_spec`: `slh_sign_internal` (algorithm 19).
- `api_generate_spec` (`SlhDsaSign.lean`): `KeyPair::generate` is
  `slh_keygen` (algorithm 21), `slh_keygen_internal` (algorithm 18) of the
  `3n` bytes the system random source draws, `SK.seed`, `SK.prf`, and
  `PK.seed` in turn, and refuses a failed draw.
- `from_secret_key_spec` (`SlhDsaSign.lean`):
  `mid::slhdsa::KeyPair::from_secret_key`, which `KeyPair::from_pkcs8` loads
  through, keeps a private key exactly when algorithm 18 makes it from its
  own seeds, and refuses others as `WrongLength` or `MismatchedPublicKey`.

Beneath them, `SlhDsaAddress.lean` proves `Address`'s setters and SHA-2
address compression (table 1 and figures 2 and 18); `SlhDsaHash.lean` the
keyed hashes `F`, `H`, `T_l`, and `PRF` one input at a time;
`SlhDsaDigits.lean` `to_int` and the WOTS+ message and checksum digits;
`SlhDsaChains.lean` WOTS+ public key recovery (algorithm 8), which hashes
the chains in lane groups, longest first; `SlhDsaVerify.lean` the climb to a
tree's root and FORS's indices and public key recovery (algorithm 17);
`SlhDsaHt.lean` hypertree verification (algorithm 13); `SlhDsaMessage.lean`
`H_msg`, `PRF_msg`, and the indices algorithms 19 and 20 read from the
digest; `SlhDsaTreehash.lean` TreeHash over a tree whose leaves come a group
of lanes at a time, which `SlhDsaFors.lean` (algorithm 16) and
`SlhDsaXmss.lean` (algorithms 6, 9, and 10) instantiate; and
`SlhDsaSign.lean` hypertree signing (algorithm 12), `sign_internal`, and key
generation's `top_root`. `Rind/SlhDsaTree.lean` holds the target-independent
address normal form and tree lemmas, `Rind/SlhDsaChainOrder.lean` the
counting sort's chain order, and `Rind/SlhDsaWots.lean` that the WOTS+
signature reconstructs the public key TreeHash computes while signing.

Each theorem takes as hypotheses that each hash's dispatch runs the routines
proven above (`Sha256Blocks`, `RunsSha512`, `RunsSha3`) and that the entry
guard returns. Aeneas cannot translate a parameter set's `Params` impl, so
each takes the set's constants (`Consts`) and that each key's `ByteArray`
impl is its byte array's (`IsBytes`). Nor can it translate the multilane
glue, `mid::sha3::shake256_xn` and each target's `sha256_finish_x8`, which
pass kernels as function pointers and lanes as arrays of borrows, so each
takes `Glue`: that they are the models in `Rind/<Arch>/SlhDsaGlue.lean`,
which quote their dispatch, padding, and lane grouping, and which
`admin/prove` checks against the Rust. Those files, with
`SlhDsaShake.lean`'s model of `shake256_xn` over either target's kernels,
prove that each lane is its input's SHAKE256 or SHA-256, from the four- and
eight-way kernels' theorems above, and `SlhDsaLanes.lean` that the multilane
`Hasher::thash` is `F`, `H`, and `T_l` of each lane. `SlhDsaShake.lean`
models only `batch`'s copying path, since its in-place path writes the same
digests to the same outputs. The random draws are
hypotheses, outside the functional spec. A message is within the SHA-2
proofs' `maxInput`, less the bytes `H_msg`, HMAC, and the API's prefix add.

The portable backend's Keccak-f, which its SHA-3, ML-KEM, and ML-DSA run, in
`Rind/Portable/Keccak.lean`, over a translation of `low/portable/keccak.rs`
under `--cfg rind_portable`: `keccak_f1600_rc_spec`, `keccak4_f1600_rc_spec`,
and `keccak_nof4_f1600_rc_spec` give each routine over any round constants
that are FIPS 202's, and nothing of the CPU. Each round is `keccak_round`
written out, which `keccak_round_spec` proves by unfolding.
`Rind/Portable/KeccakDispatch.lean` states them as `Rind/<Arch>/KeccakDispatch.lean`
does, over `mid::sha3::RC`, with `generic::keccak8`'s eight states four at a
time, as on aarch64, and assumes `RunsSha3`, the entry guard alone.

ML-KEM's polynomial arithmetic, against FIPS 203 as SymCrypt's Lean spec
(`Rind/SymCrypt/MlKem.lean`, MIT) states it, and of rind's Rust the coding
below it and, on portable, aarch64 and x86_64 with AVX2 or without, the construction
above it for ML-KEM-512, ML-KEM-768, and ML-KEM-1024: the matrix sampling,
K-PKE, the key encapsulation, the decapsulation key parsing, and the API, with
ML-KEM-1024's eight-way matrix sampling on x86_64 with AVX-512 VBMI and VBMI2:

- `NTT_get`, `NTTInv_get` (`Rind/MlKem.lean`): Algorithms 9 and 10 compute
  the residues FIPS 203's Equations (4.12) and (4.13) define, and back;
- `forwardNtt_eq`, `inverseNtt_eq`, `mulcache_eq`, `basemul2Even_eq`,
  `basemul2Odd_eq` and their rank-3 and rank-4 kin, and `tomont3329_eq`
  (`Rind/S2nMlKem.lean`): the specs
  s2n-bignum's aarch64 ML-KEM routines' theorems state are FIPS 203's `NTT`,
  its `NTTInv` times 2^16, and its `MultiplyNTTs` times 2^-16;
- `avx2ForwardNtt_eq`, `avx2InverseNtt_eq`, `avx2Mulcache_eq`, and
  `pmulaccred0K3_eq` and its siblings: the same for the x86_64 routines, which
  keep FIPS 203's coefficients in the AVX2 order.

`admin/prove` translates ML-KEM in a pass of its own on each target, into
`Rind/<Arch>/MlKem/{Types,Funs}.lean`, in the namespace `rind.<arch>.mlkem`
under the target's, so an edit to it rebuilds only the proofs below, which
`open` that namespace, and not every proof of the target. That pass leaves
the rest of rind opaque, and reaches the target's translation for it, as the
HKDF and PBKDF2 pass does. It translates the error types, whose constructors it
builds, too. `admin/prove` drops the shared declarations after checking
that they match without doc comments and the proved slice inequality default.
`Rind/<Arch>/MlKem/FunsExternal.lean` gives SHAKE's padding byte, which the
target reads as a value, as the computation this pass calls.
On x86_64 and aarch64, `MlKem/AssemblyExternal.lean` keeps the opaque
polynomial routines beside the translated family types they use. The portable
family translates those operations directly.

ML-KEM's decompression, message coding, and CBD sampling, in
`Rind/X86_64/MlKemCoding.lean`, which `admin/prove` also writes for aarch64 and
portable. They are the same Rust for ML-KEM-512, 768, and 1024, and rest
on no axiom:

- `decompress_spec`: `mid::mlkem::decompress::<D, L>` writes FIPS 203's
  `Decompress_D(ByteDecode_D(bytes))`, each coefficient in `[0, q)`, for
  every `D` from 1 to 11 and `L = 32 * D` bytes, so for the 4, 5, 10, and 11
  bits a ciphertext's halves take;
- `from_message_bits_spec`: K-PKE's message, as a polynomial, is
  `Decompress_1(ByteDecode_1(m))`;
- `to_message_bits_spec`: the message K-PKE decrypts is
  `ByteEncode_1(Compress_1(f))` of a polynomial `f`, given Rust coefficients
  each in `[0, q)` and equal to `f`'s modulo `q` (`Holds 0 3328`), so its
  caller must show the coefficients canonical, not only congruent: `-1`
  stands for the same element as 3328 but does not meet it;
- `sample_cbd2_spec`, `sample_cbd3_spec`: `mid::mlkem::sample_cbd2` and
  `sample_cbd3` write FIPS 203's `SamplePolyCBD_2` and `SamplePolyCBD_3` of
  their bytes, each coefficient in `[-η, η]` (`Holds (-η) η`). Each sums
  bits with masked adds: `sample_cbd2` adds a byte's even bits to its odd
  bits, which `cbd2_byte` checks for all 256 bytes by `decide`, and
  `sample_cbd3` sums each field of a word at once, which `cbd3_field` shows
  carries nothing into the next field, by arithmetic rather than
  `bv_decide`.

`Rind/X86_64/MlKemGeneric.lean` proves that `low::generic::mlkem::compress`
writes FIPS 203's `ByteEncode_D(Compress_D(f))` for `D = 4, 5, 10, 11` and
coefficients in `[0, q)`, and, as aarch64's below, that `mlkem_frombytes`
writes each raw 12-bit field. The x86_64 extraction covers the Rust shared by
x86_64 without AVX2, armv7, and the portable backend.

On aarch64, where s2n-bignum has no routine for it, rind runs
`low::generic::mlkem`'s Rust for 12-bit unpacking, which
`Rind/Aarch64/MlKemGeneric.lean` proves, on no axiom: `mlkem_frombytes`
writes each raw 12-bit field, in `[0, 4096)`, so each coefficient is
`ByteDecode_12`'s modulo `q` but not yet reduced (`Holds 0 4095`); the
`mlkem_reduce` after it makes it canonical.
Ciphertext compression there is mlkem-native's NEON assembly, which HOL Light
proves, and `admin/prove bytes` checks rind's build of it, and of x86_64's
AVX2 compression, against the code those proofs list, and the constant table
statics it configures against the proofs' tables; which table a wrapper passes
is not part of that check.

`Rind/{Aarch64,X86_64}/MlKemCompressCt.lean` proves `VG.ConstantTime` for
each of the eight bodies in `verified-garbage/RindIsa/{AArch64,X86_64}/MlKemCompress.lean`
using the target's `Taint.lean` checker. Two completed runs agree on every
branch and memory address given the same input and output pointers, table
pointer where present, and on AArch64 the same stack pointer. All memory
bytes and vector registers may differ. Only NEON's 4- and 5-bit routines
branch, both on a counter initialized to four.

As in VG, the model faults if a doubling multiply saturates, which requires
both inputs to be the most negative signed lane value. The 4-, 10- and
11-bit routines build their multipliers (`0x09d8`, `0x275f6ed0`, `0x4ebedda0`)
from immediates. The 5-bit routine loads its multiplier from the table
at X2. Rind's `COMPRESS_D5_TABLE` supplies `0x013b` in every lane. The
theorem excludes faulting runs with other tables.

The traces end before the ABI return to the caller's public address.
`admin/prove lean` compares the release bytes including that return and
AVX2's preceding `vzeroupper`. `admin/prove vg` cosimulates the instructions
and branch conditions registered through `RindIsa/Proven.lean`. BINSEC
checks the Rust calls in `decaps_rind`'s re-encryption through
`kpke_encrypt` on both targets.

`Rind/Aarch64/MlKemRoutines.lean` restates the HOL Light theorems about the
routines aarch64's ML-KEM runs as one axiom per wrapper in
`low::aarch64::mlkem`: s2n-bignum's NTT, inverse NTT, mulcache, base
multiplication for ranks 2, 3, and 4, reduction, Montgomery conversion, 12-bit
packing, and rejection sampling, and mlkem-native's compression to 4, 5, 10,
and 11 bits, the widths a ciphertext's halves take. The zeta tables the
theorems assume are not trusted: `admin/prove` writes s2n-bignum's from its HOL Light sources into `MlKemTables`, and the
kernel checks rind's against them. The rejection sampler's 4096-byte table,
too long a literal for Lean, is the exception: its wrapper stays opaque, and
`admin/prove` checks the table's text is s2n-bignum's. The specs after the
axioms state each routine in FIPS 203's terms.

`Rind/X86_64/MlKemRoutines.lean` does the same for x86_64 with AVX2
(`HasAvx2`), where `low::x86_64::mlkem`'s dispatching wrappers are translated
and each generated axiom covers the AVX2 routine a wrapper calls, including s2n-bignum's NTT,
inverse NTT, mulcache, base multiplication for ranks 2, 3, and 4, reduction,
12-bit packing and unpacking, and reordering, and mlkem-native's compression
to 4, 5, 10, and 11 bits.
The rejection sampler's axiom is about s2n-bignum's routine called with its
table, which stays opaque. The kernel checks rind's `Q_DATA` against s2n-bignum's
`qdata_full`, which `admin/prove` writes into `X86_64/MlKemTables`, and
`admin/prove` checks the rejection table's text as on aarch64. Each routine
takes its arrays as `MlkemPoly`, `MlkemMulCache`, or `QData`, whose types
align them to 32 bytes, so the axioms' alignment premise holds for every safe
call. The AVX2 routines keep a polynomial in the NTT
domain in their own order, so the specs state it in the layout `avx2Layout`
(`LHolds`): the forward NTT writes it, the inverse NTT reads it, and 12-bit
packing and unpacking read and write it, which is FIPS 203's `ByteEncode_12`
and `ByteDecode_12` because s2n-bignum's reordering is the same permutation
(`avxUnorder_eq`).

`Rind/X86_64/MlKemPortable*.lean` prove, on no axiom, the Rust port of
mlkem-native's portable C arithmetic in `low::generic::mlkem_poly`, which
x86_64 runs when the AVX2 check returns no token, as armv7 and the portable
backend do, keeping FIPS 203's coefficient order: the Barrett and Montgomery
reductions and scaled field multiplication over FIPS 203's field, the
polynomial reduction and Montgomery conversion, `mlkem_ntt_spec` (FIPS 203's
`NTT`, each coefficient within 22327 of 0, inside s2n-bignum's 23594, by a
bound that grows each layer), `mlkem_intt_spec` (its `NTTInv` of coefficients
times 2^-16), `mlkem_mulcache_compute_spec`, `mlkem_basemul_k2_spec`,
`mlkem_basemul_k3_spec`, and `mlkem_basemul_k4_spec` (two, three, or four
`MultiplyNTTs` summed, times 2^-16, through one loop whose `i32` sums of at
most eight products stay below 2^30), `mlkem_tobytes_spec` (`ByteEncode_12`),
and `mlkem_rej_uniform_vartime_spec`, which keeps the candidates s2n-bignum's
routine keeps (`rejOut`). The loops are counted rather than zipped or
chunked, which Aeneas's translation takes. Each NTT layer runs its blocks a
chunk at a time and each block's butterflies a tile at a time, so LLVM
vectorizes it within blocks, which made decapsulation faster than the zipped
loops did on x86_64, without AVX2 and on the portable backend (armv7 is
unmeasured); the layer proofs hold for any chunk of whole blocks (a multiple of
twice the block's half) dividing 256 and any tile dividing the block's half.

`Rind/<Arch>/MlKemLayout.lean` gives all three targets' routines one set of names:
`Simd`, what the CPU needs (on x86_64 that the AVX2 check returns, with AVX2
or without, and nothing on aarch64 or portable); `lay`, where a coefficient in the NTT
domain sits (`avx2Layout` on x86_64 with AVX2, and otherwise FIPS 203's own
order); `NHolds` and its kin, the specs in that order; and a `poly_*_spec` per
routine. So the construction's proofs above it are written once, in
`Rind/X86_64/`, and `admin/prove` writes aarch64's and portable's copies, dropping the lines
between `-- BEGIN x86_64` and `-- END x86_64` that only x86_64's translation
needs, and x86_64's hypothesis that its AVX-512 probe answers for a rank-4
matrix (`Probes8x`). Each proof is over a parameter set `ps`, and unrolls
FIPS 203's loops over the rank `k` by cases. `Rind/X86_64/MlKemPoly.lean` lifts the routines to `mid::mlkem`'s
vectors: the NTT, mulcache, inverse NTT, dot product, reduction, 12-bit
coding, and coefficient-wise sums and differences. The following proofs use
the contracts of the routines and sponge on each backend. On x86_64 and
aarch64 these include axioms for the assembly they call. On portable, Lean
proves the contracts over the Rust translation with no additional axioms.

`kpke_decrypt_fips` (`Rind/X86_64/MlKemPke.lean`): on all three targets,
`DecapKey::kpke_decrypt` is FIPS 203's `K-PKE.Decrypt` (Algorithm 15) for
each parameter set. Aeneas does not translate a set's
`Params` impl, so the theorem takes it as a parameter, and `IsSet` states what
the set's is: its constants, and its types' `FixedArray` impls those of
arrays.

`sample_poly_cbd_spec` (`Rind/X86_64/MlKemCbd.lean`, which `admin/prove` also
writes for aarch64 and portable): `mid::mlkem::sample_poly_cbd` with η of 2 or 3 writes
FIPS 203's `SamplePolyCBD_η(PRF_η(σ, N))` into each polynomial it fills, `N`
counting up from its first, each coefficient in `[-η, η]`, hashing up to four
inputs at once, through `shake256_batch_spec` for η = 2 and the eight-lane
`shake8x_squeeze_spec` for η = 3.

`kpke_encrypt_fips` (`Rind/X86_64/MlKemEncrypt.lean`): on all three targets,
`Decoded::kpke_encrypt` is FIPS 203's `K-PKE.Encrypt` (Algorithm 14) for
each parameter set, given a `Decoded` whose `t̂` and transposed matrix are those the
encapsulation key encodes (`DecodedHolds`). `kpke_encrypt_spec` states the ciphertext from rind's side, and
`encrypt_eq` unrolls the spec's loops to the same terms.

`decoded_new_spec` (`Rind/X86_64/MlKemSample.lean`): on all three targets,
`Decoded::new` of an encapsulation key decodes `t̂` and samples the
transposed matrix as `DecodedHolds` states, so `kpke_encrypt_fips` holds of
the key's bytes. With AVX2 or on aarch64 it also uses s2n-bignum's rejection
sampling axiom. It returns `DecodedHolds` when FIPS 203's `SampleNTT` finishes on every matrix
input (`Halts`), and diverges without failing or panicking otherwise. `sample_ntt_spec`
covers `sample_ntt` for every rank: on x86_64 a rank-4 matrix runs the
eight-way sampler `sample_ntt_fips` below proves where the CPU has AVX-512,
and the four-way one on each half where it does not (`samples8x_fallback`),
so there it assumes the CPU's AVX-512 probe answers (`Probes8x`). The four-way
sampler hashes four polynomials at a time through `shake128x4_squeeze_spec` and the
rest one at a time, takes each one's first three blocks through the rejection
sampler and then a block at a time through `tail_case`, and writes SHAKE128's
first 256 12-bit candidates below `q`. `sampleNTT_eq` (`Rind/MlKemSample.lean`)
shows, with no Rust, that those are `SampleNTT`'s, through the spec's
incremental sponge. `tail_case`'s proof and the inputs' layout are in
`Rind/X86_64/MlKemTail.lean`, which `admin/prove` also writes for aarch64 and portable,
since x86_64's eight-way sampling below runs them too.

`sample_ntt_fips` (`Rind/X86_64/MlKemSample8x.lean`): on x86_64 with AVX-512
F, BW, VL, VBMI, and VBMI2 (`RunsMlKem8x`) and with the SHA-3 entry guard and
dispatch hypotheses (`RunsSha3`), `sample_ntt` writes ML-KEM-1024's matrix or
its transpose. Polynomial `4i + j` is FIPS 203's `SampleNTT(ρ ‖ j ‖ i)`, or
`SampleNTT(ρ ‖ i ‖ j)` for the transpose, when `SampleNTT` finishes on every
input, and diverges without failing or panicking otherwise. The
proof uses s2n-bignum's Keccak-f axiom for the tails. It samples eight
polynomials at a time on
`low::x86_64::mlkem_sample_poly_ntt_8x`, which `sample_poly_ntt_8x_avx512_spec`
proves: it lays each padded input into the eight-way Keccak-f's vectors,
whose proof `Rind/X86_64/Keccak8Avx512.lean` gives, and of each of three
blocks keeps the 12-bit candidates below `q`, 32 at a time, through
`VPERMB`, `VPSRLVW`, `VPCMPUW`, and `VPCOMPRESSW` over `Rind/X86_64/Simd.lean`'s
models and `Rind/X86_64/FunsExternal.lean`'s hand models of its load and
stores, then hands back each tail's state, from which `tail_case` fills the
rest. Without the CPU features it falls back to four at a time, over
s2n-bignum's AVX2 rejection sampling, whose HOL Light theorem
`Rind/X86_64/MlKemRoutines.lean` restates, or without AVX2 the proved
portable Rust sampler, and `samples8x_any`
(`Rind/X86_64/MlKemSample.lean`) composes the two.

`kpke_keygen_fips` (`Rind/X86_64/MlKemKeygen.lean`): on all three targets,
`DecapKey::kpke_keygen` is FIPS 203's `K-PKE.KeyGen` (Algorithm 13) for
each parameter set, and the encapsulation key it returns holds its bytes,
their hash, and the decoded form `kpke_encrypt_fips` takes (`EkHolds`). It uses
the same sampling contracts, returning `K-PKE.KeyGen` when `SampleNTT` finishes
on every matrix input and diverging without failing or panicking otherwise. `mul_add_spec` and `transpose_spec` state
`Coeffs::mul_add` and `Coeffs::transpose`, and `keygen_eq` unrolls the spec's
loops to the same terms. On x86_64 it covers both of `kpke_keygen`'s bodies
for ML-KEM-768: a CPU with AVX2 but not AVX-512 VL (`HaveAvx512Vl`) runs
`kpke_keygen_interleaved`, which squeezes each matrix row's three SHAKE128
lanes in one four-way permutation beside the noise's SHAKE256 and `H(ek)`'s
SHA3-256, and `kpke_keygen_interleaved_spec`
shows it returns what the plain body does, over
`Rind/X86_64/MlKemKeygenRow.lean`'s specs for each row's lanes.

`Rind/X86_64/MlKemKem.lean` composes them to FIPS 203's internal functions
for each parameter set on all three targets, where rind's arithmetic runs:
`encaps_rind_fips` and `decaps_rind_fips` state `EncapKey::encaps_rind` as
`ML-KEM.Encaps_internal` (Algorithm 17) and `DecapKey::decaps_rind` as
`ML-KEM.Decaps_internal` (Algorithm 18), the latter over the constant-time
compare's contracts (derived from generated axioms in `Rind/X86_64/CtEqual.lean`
and `Rind/Aarch64/CtEqualBindings.lean`, and `Rind/Portable/CtEqual.lean`'s
proof over hand models) and
`ct_copy_spec`; and the
entry points each `Params` method calls reach them: `decaps_mitigated_fips`,
for a key that holds its decoded form, as every key rind's arithmetic makes
does, and, on every CPU whose VG check returns (`VgEncapsChecks`), where x86_64's
AVX2 check returns (`Simd`), `encaps_mitigated_fips` and `MlKemKem.parse_mitigated_fips`, which accepts a key exactly when FIPS
203's encapsulation key check (`Encaps.KeyCheck`, section 7.2) does. Where
VG's encapsulation runs, for ML-KEM-768 on every x86_64 CPU and on aarch64
CPUs with the SHA-3 instructions, the two compose VG's contracts in
`Rind/<Arch>/VgMlKem.lean` with `Rind/VgMlKemSpec.lean`, which proves VG's
FIPS 203 spec SymCrypt's at ML-KEM-768 (`ekCheck_eq`, `encapsInternal_eq`),
and encapsulation falls back to rind's arithmetic where VG's `SampleNTT`
reaches its bound; elsewhere they run rind's (`parse_rind_fips`). Over rind's
own arithmetic, `parse_mitigated` refuses a key failing the modulus check
before sampling, whether or not `SampleNTT` would finish, and returns a key
passing it exactly when `SampleNTT` finishes on every matrix input (diverging
without failing or panicking otherwise). VG's check samples nothing.
For encapsulation, `sampleNTT_halts` takes the bounded loop's iteration count
as a witness for `Halts`. `sampleMatrix_halts` lifts this to every matrix entry
and `encapsInternal_halts` to the transpose sampled from the key. If any
sample diverges, VG cannot return a ciphertext and rind's fallback diverges
without failing or panicking.

`Rind/X86_64/MlKemDecapKey.lean` covers a decapsulation key from outside
rind, FIPS 203's encoding `dk`: `MlKemDecapKey.parse_mitigated_fips` states
that `DecapKey::parse_mitigated`, which `Params::parse_decap_key` runs,
accepts it exactly when it passes the decapsulation input check
(`Decaps.KeyCheck`, section 7.3), the encapsulation key check on the `ek` it
holds, and the same modulus check on `dkPKE`, which FIPS 203 does not ask for
but Wycheproof holds such a key to (`Accepted`); `from_bytes_mitigated_fips`,
that `DecapKey::from_bytes_mitigated`, the input check alone that rind's
ACVP unit tests check, accepts it exactly when `Decaps.KeyCheck` does; and
`decaps_parsed_fips`, that `decaps_mitigated` of the key either returns is
FIPS 203's `ML-KEM.Decaps` (Algorithm 21) on `dk`. `from_bytes_mitigated` checks
`H(ek)` before sampling the matrix, returning `None` on a bad hash
unconditionally; `parse_mitigated` runs its two modulus checks first and then
calls `from_bytes_mitigated`, returning `Err(MismatchedPublicKey)` on a bad
hash before sampling. Both return the decoded key when `SampleNTT` finishes on
every matrix input, and diverge without failing or panicking otherwise.
`encode_spec` states that `DecapKey::encode`, which `as_bytes` runs, writes
`dkPKE ‖ ek ‖ H(ek) ‖ z`. Key generation and decapsulation, which
`DecapKey::decode` serves, are here too, on every CPU whose check for VG's
`KeyPair` returns: `MlKemDecapKey.keygen_mitigated_fips` states
`keygen_mitigated` as `ML-KEM.KeyGen_internal` (Algorithm 16, from the seed
`d ‖ z`), through VG's key generation where it runs, for ML-KEM-768 on x86_64
with AVX-512, whose key `decode … false` splits into fields with no decoded
form (`decode_any_spec`), and through rind's arithmetic elsewhere or where
VG's `SampleNTT` reaches its bound. `decaps_undecoded_fips` states
`decaps_mitigated` of a key without its decoded form as
`ML-KEM.Decaps_internal` on its encoding: through VG's decapsulation where it
runs, and otherwise through `decode … true` and rind's arithmetic, returning
`Decaps_internal` when `SampleNTT` finishes on every matrix input and diverging
without failing or panicking otherwise. Both compose VG's contracts with
`keyGenInternal_eq` and `decapsInternal_eq`. As for encapsulation,
`keyGenInternal_halts` and `decapsInternal_halts` show that VG can return a
result only if all nine samples finish, even for implicit rejection. `decaps_parsed_fips` covers
either kind of key that holds `dk` (`DkHolds`, whose encapsulation key holds
its decoded form or none, `EkHas`).

Aeneas does not translate the layer above those entry points: `high::kem`'s
`Algorithm` trait and generic keys, and `mid::mlkem`'s `FixedArray`, `Vector`,
and `Params` impls, whose `algorithms!` impls hold each set's constants and
the MXCSR mitigation, all require auto traits whose built-in impls it cannot
translate. `Rind/X86_64/KemModel.lean`, which `admin/prove` also writes for
aarch64 and portable, models that Rust by hand and quotes it, and `admin/prove` checks the
quote and that no translated function calls a `Params` method.
`Rind/X86_64/MlKemApi.lean` proves the API over it on all three targets,
for each set's impl (`params ps`):
`DecapsulationKey::from_seed`, `generate`, and `new` return a key that holds
the decapsulation key it encodes (`KeyHolds`), and `decapsulate` is
`ML-KEM.Decaps` on it (`decapsulate_fips`), where x86_64's AVX2 check returns, with AVX2 or without
(`Simd`), on
every CPU whose check for pyca/verified-garbage's key generation and
decapsulation returns (`VgKeyPairChecks`), through VG's routines where they
run. The API refuses invalid inputs before sampling. Whenever a matrix must
be sampled, including for decapsulation with no decoded form, it returns
FIPS 203's result exactly when every `SampleNTT` finishes and diverges without
failing or panicking otherwise. The public key a generated key holds
keeps its bytes and hash, and its decoded form only where VG's encapsulation
does not run: `DecapKey::encapsulation_key` drops it where VG encapsulates,
and decapsulation reads only the key's own. `EncapsulationKey::new`,
`encapsulate`, and `Message::encapsulate` are the encapsulation key check and
`ML-KEM.Encaps` on every CPU whose VG check returns (`VgEncapsChecks`), for
each parameter set; a key VG's check parsed holds neither its hash nor its
decoded form (`EkHas`).

`Rind/MlKemCoding.lean` states what they need of the spec, with no Rust:
`ByteEncode_bit`, `ByteDecode_get`, and `SamplePolyCBD_get` give each bit or
coefficient of FIPS 203's `ByteEncode`, `ByteDecode`, and `SamplePolyCBD`,
which the spec writes as loops, and `Compress_val` and `Decompress_val` give
`Compress` and `Decompress`, which it writes as rounded rationals, as
quotients of naturals. K-PKE calls them, and so do x86_64's routine specs.

X-Wing's construction on x86_64 and aarch64, against
draft-connolly-cfrg-xwing-kem as rind pins it, transliterated in
`Rind/XWing.lean` over SymCrypt's FIPS 202 and FIPS 203 specs, in
`Rind/X86_64/XWing.lean`, which `admin/prove` also writes for aarch64.
Aeneas cannot translate `mid::xwing`'s keys or `impl Algorithm for XWing`,
which are generic over `MlKem768: Params`, so
`Rind/X86_64/XWingModel.lean` models them over the translated combiner,
ciphertext split, SHAKE256 sponge, and X25519 wrappers
(`PrivateKey::from_array`, `PublicKey::from_array`, and
`diffie_hellman_unchecked`, which `Rind/X86_64/X25519.lean` states), and
takes ML-KEM-768's key type and methods as a structure `M`. The theorems take
ML-KEM-768 as contracts on `M`, hypotheses no axiom states, so they hold
whichever backend runs it: `KeygenHolds` (key generation from `d ‖ z` holds
FIPS 203's `ML-KEM.KeyGen_internal`), `PublicHolds` (its encapsulation key
and that key's bytes), `FromBytesHolds` (parsing accepts exactly the keys
`Encaps.KeyCheck` does), `EncapsHolds` (`ML-KEM.Encaps_internal`), and
`CiphertextHolds` and `DecapsHolds` (`ML-KEM.Decaps_internal` of every
1,088-byte ciphertext). The rest is X25519's, as `cpuX25519Base o` of the base point, in key
expansion and encapsulation's `ct_X`, and `cpuX25519 o` of a peer share, and the SHA-3 sponge's, under
`Runs`, `RunsSha3`, `CurveIfma o`, and, where a secret is agreed,
`CurveIfmaLadder o`:

- `xwing_generate` and `xwing_from_seed`: the key keeps its seed and is the
  draft's `expandDecapsulationKey` of it (`Expands`): ML-KEM-768's key from
  SHAKE256's first 64 bytes, and the X25519 scalar and public key from the
  next 32;
- `xwing_public_key` and `xwing_encapsulation_key_bytes`: its encapsulation
  key's 1,216 bytes are `GenerateKeyPairDerand`'s, `pk_M ‖ pk_X`;
- `xwing_parse_encapsulation_key`: a key of another length than 1,216 bytes
  is refused, and one of that length is accepted exactly when its ML-KEM-768
  half passes FIPS 203's modulus check, with any X25519 half;
- `xwing_encapsulate`: for the 64 bytes the random source drew, the secret
  and ciphertext are `EncapsulateDerand`'s, and a failed draw is refused;
- `xwing_parse_ciphertext`: exactly the 1,120-byte ciphertexts parse;
- `xwing_decapsulate`: every ciphertext decapsulates to the draft's
  `Decapsulate`, small-order X25519 shares included;
- `combiner_spec`: the combiner hashes exactly
  `ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖ XWingLabel`, with the transmitted `ct_X` and
  `pk_X` bytes.

`Rind/X86_64/XWingApi.lean`, which `admin/prove` also writes for aarch64,
discharges the ML-KEM-768 contracts with `MlKemApi`, `MlKemKem` and
`MlKemDecapKey`. Both axiom ledgers pin the five public operations.
The three timed in `rind-bench/benches/xwing.rs` use `rind::kem::XWing`.
TLS's `X25519MLKEM768` concatenates shares and secrets separately.

- `keygen` covers the random draw, SHAKE256 expansion, the X25519 base
  point and construction of the cached public key. A failed draw returns
  before sampling. `from_seed` checks the length and expands the same way,
  preserving even an all-zero seed. Both return the draft's key exactly
  when FIPS 203's nine matrix samples finish, and otherwise diverge without
  failing or panicking. A successful bounded VG key generation witnesses
  all nine finite prefixes. If VG reaches its bound, rind samples from the
  same seed.
- `encapsulate` exports the cached key and reparses the 1,216 bytes before
  drawing randomness. `parse_encapsulation_key` checks length and the ML-KEM
  modulus. VG leaves the key unhashed and undecoded. The other path samples
  the matrix after the checks and diverges if sampling never finishes.
  Encapsulation uses the base point for the ephemeral public key, the ladder
  for the peer share and SHA3-256 for the combiner.
- `decapsulate` exports and reparses the 1,120 ciphertext bytes, uses the
  loaded key and the peer-share ladder, and covers implicit rejection and
  small-order shares. It does not expand the seed again.

The cached key invariant `KeyAs` includes `DecapAs` and `EkAs`. Both carry
`ParseHalts` for the encoded ML-KEM key. Its last 32 bytes are key
generation's matrix seed, and transposing swaps the same nine indices.
Thus neither timed operation on a generated key assumes fresh samples
finish, even if the parser discards the decoded matrix or a bounded VG
call falls back to rind. The timed encapsulation proof is specific to keys
with this invariant. The parser theorem also covers arbitrary received keys.
On the non-VG path its sampling premise and the returned modulus check
supply `ParseHalts` for the parsed key. A VG parse alone establishes no
such fact.

`VgKeyPairChecks` and `VgEncapsChecks` ask that the two selectors return.
Both selectors are opaque on x86_64. The first selects VG with AVX, AVX2
and AVX-512 F, BW and VL.
A decoded key uses rind's arithmetic directly. An undecoded key first tries
VG where available. The second always returns a token for VG's modulus
check and encapsulation on x86_64. `Rind/Aarch64/XWingDispatch.lean`
shows that aarch64 never uses VG for key generation or decapsulation and
selects it for parsing and encapsulation exactly with SHA3. The arithmetic,
Keccak, X25519 and VG contracts have the same object-code and model
boundaries as the individual proofs above.

Ed25519 on x86_64 and aarch64, from the signature API's `ed25519::KeyPair`
and `ed25519::PublicKey` to s2n-bignum's routines and the SHA-512 proof above, in
`Rind/X86_64/Ed25519.lean`, and for verification in
`Rind/X86_64/Ed25519Verify.lean`, which checks a multiple of RFC 8032's
equation with half-size scalars, both of which `admin/prove` also writes for
aarch64. On x86_64 these assume `NoCurveIfma`, that the CPU lacks AVX-512
IFMA, and `ed25519_public_key_new` also assumes `NoAvxIfma`, since a loaded
public key verifies on the re-encoded AVX-IFMA routines where the CPU has
them, which no proof covers yet. On aarch64, wide cores run the proven `_alt` point routines and narrow cores (Cortex-A72, Cortex-A76, and Neoverse N1) run the `_narrow` schedules, which these theorems do not cover:
them, which `ed25519_public_key_new_avx_ifma` below covers:

- `ed25519_generate`: the key pair's seed is the 32 drawn bytes, and a failed
  draw is refused;
- `ed25519_from_seed_and_public_key`: a seed that is not 32 bytes is refused,
  so is a public key that is not the seed's, and otherwise the key pair's
  seed is the seed;
- `ed25519_sign`: the signature's bytes are RFC 8032's PureEd25519 signature
  of the message under the seed;
- `ed25519_key_pair_public_key`: the public key's bytes are RFC 8032's public
  key of the seed;
- `ed25519_public_key_new` (x86_64): a public key is refused unless it is 32
  bytes, refused if its low 255 bits are one of libsodium's seven small-order
  y-coordinates, refused unless it encodes a point of the group, and
  otherwise its `verify` accepts exactly the signatures `ed25519Verifies`
  accepts with that point: 64 bytes, S below L, and R the encoding of SB - kA,
  for k the hash reduced mod L, rind's cofactorless check;
- `ed25519_key_pair_verify` (x86_64): a key pair's public key verifies the
  same way, with its point the base point times its secret scalar.

The spec, in `Rind/Ed25519.lean`, is RFC 8032 over HOL Light's
`edwards25519_group`, whose multiplication and power transliterate HOL Light's
`edwards_add` and `group_pow`, with s2n-bignum's `ed25519_encode` and
`ed25519_decode` of its points. `Rind/Ed25519Group.lean` proves they are the
addition and multiples of the twisted Edwards group in `Rind/Edwards.lean`,
with no axiom. Each theorem
assumes `Runs` and `RunsSha512`, and each with a message bounds it at
2^64 - 64 bytes. On x86_64 the two that verify also assume `MsmRuns`, that
`HaveAvx2::check_ed25519_verify` answers and `Mcdt::enter` returns, both
opaque: `Rind/X86_64/Ed25519MsmDispatch.lean` proves the multi-scalar
multiplication on both of the dispatch's paths, curve25519-dalek's AVX2 port
where the check finds it and s2n-bignum's point routines otherwise, for
scalars below 2^255, which the half-size split's are. `admin/prove`
translates the AVX2 port, and of it `Rind/Ed25519Points.lean` proves its point formulas
over the field and `Rind/X86_64/Ed25519Avx2Table.lean` its static tables;
`Rind/Ed25519Avx2Arith.lean`, `Rind/X86_64/Ed25519Avx2Vec.lean`, and
`Rind/X86_64/Ed25519Avx2Field.lean` model its field arithmetic over the lanes
as the intrinsics it calls and prove each operation's limbs, and
`Rind/X86_64/Ed25519Avx2Points.lean` its point operations over those models,
keeping their limbs' bounds and giving the double, sum, cached point, and
negation, with `FunsExternal.lean` modelling its `transmute`s `v` and `lanes`
by hand; `Rind/X86_64/Ed25519Avx2Lanes.lean` proves every translated field
and point operation computes its model, so the translated doubling, addition,
`Cached::from`, and `Cached::neg` keep their bounds and compute the double,
sum, cached point, and negation; and `Rind/X86_64/Ed25519Avx2Loop.lean` its
table reads, digit additions, odd-multiple tables, and loop, so `msm` returns
the sum's projective coordinates given `Fe4::new`'s and `Fe4::split`'s limb
specs, which `Rind/X86_64/Ed25519Avx2Words.lean` proves, and
`Rind/X86_64/Ed25519Avx2Msm.lean` the wrapper `edwards25519_msm`, given its
scalars' top bits clear and `Mcdt::enter` returning. aarch64 runs the
multiplication over s2n-bignum's routines on every CPU, so its copy drops the
hypothesis and the scalars' bound. `Rind/X86_64/Ed25519Msm.lean`
proves that multiplication, `low::generic::edwards25519_msm`, computes
`[b]B + [s0]P0 + [s1]P1` over the contracts of s2n-bignum's
`edwards25519_epadd`, `edwards25519_epdouble`, and `edwards25519_pdouble`,
given in each target's `S2nBignum.lean`: on x86_64 for them and their `_alt`
twins, and on aarch64 for the `_alt` twins it runs under the plain names, as
for `bignum_mul_p25519`, which turns a key into extended coordinates. Its static
tables of `B`'s and `[2^128]B`'s odd multiples checked in the kernel and its
recoding's sum from `Rind/X86_64/Naf.lean`. `Rind/Ed25519Group.lean` proves
the group's orders: every point times 8L, and the base point times L, is the
identity. From them its `half_size_iff` proves
that the half-size check accepts exactly what `ed25519Verifies` does, and
`Rind/X86_64/HalfSize.lean` proves that `mid::half_size::split` returns
`u ≡ v k (mod 8L)` with `v` odd and below 2^128.
`ed25519_key_pair_verify` takes the base point's multiples to be points of the
group from `Rind/Ed25519Group.lean`'s `edOnCurve_pow`. The `ed25519` module calls no function pointer, so these theorems are
about its translation, with no hand model.

Ed25519 on armv7, from the same API to curve25519-dalek's serial 32-bit
backend, in the same six theorems, in `Rind/Armv7/Ed25519.lean`, which
follows x86_64's above `mid::ed25519`, whose portable code calls dalek. It
hashes through `Rind/X86_64/Sha512Context.lean`'s proof of SHA-512's
context, which `admin/prove` writes for armv7. `RunsSha512` assumes the
entry checks pass and CPU feature detection returns. Either result of
the NEON check selects a routine whose FIPS 180-4 contract
`Rind/Armv7/Sha512Entry.lean` restates from `armv7/sha512_armv4.ml`.
`Point::from_bytes`
decodes with dalek's lenient `decompress` after refusing a y at or above p
and an x of zero with the sign bit set, and the theorems prove those checks
make it `edDecode`. They rest on the axioms `Rind/Armv7/Dalek.lean` restates
for the dalek functions each calls, which
[curve25519-dalek's proofs](#curve25519-daleks-proofs) describes, and those
that hash on `Rind/Armv7/Sha512Entry.lean`'s restatements of the two SHA-512 theorems.

Ed25519 on x86_64 CPUs with AVX-512 IFMA, from the same API to
pyca/verified-garbage's key-pair derivation, signing, and verification, in
`Rind/X86_64/Ed25519Ifma.lean`, stated in VG's RFC 8032 spec,
`VerifiedGarbage.Spec.Ed25519`, over bytes as VG takes them, `bvs`. Each
assumes `CurveIfma (some t)`, that the IFMA check returns a token:

- `ed25519_generate_ifma`: the key pair's seed is the 32 drawn bytes, and a
  failed draw is refused;
- `ed25519_from_seed_and_public_key_ifma`: a seed that is not 32 bytes is
  refused, so is a public key that is not VG's `publicKey` of the seed, and
  otherwise the key pair's seed is the seed;
- `ed25519_sign_ifma`: the signature's bytes are VG's `sign` of the message
  under the seed;
- `ed25519_key_pair_public_key_ifma`: the public key's bytes are VG's
  `publicKey` of the seed;
- `ed25519_public_key_new_ifma`: a public key is refused unless it is 32
  bytes, refused if its low 255 bits are one of libsodium's seven small-order
  y-coordinates, refused unless it encodes a point of the group, and
  otherwise its `verify` accepts exactly the signatures VG's `verify` accepts
  with those bytes;
- `ed25519_key_pair_verify_ifma`: a key pair's public key verifies the same
  way.

Each rests on the axiom of the VG routine it calls, in
`Rind/X86_64/VgCurve25519.lean`, and proves rind's glue: that a key pair
keeps the digest and public key VG's key-pair derivation wrote, so signing's
precondition, that they are some seed's, holds, and key loading's checks,
which run rind's s2n-bignum decoding on every CPU. Each with a key pair
assumes it came from those two constructors (`VgKeyPairOf`); the
constructors and `ed25519_public_key_new_ifma` assume `Runs`, and
`ed25519_public_key_new_ifma` also that the entry guard holds, which
the theorems above take from `RunsSha512`. Unlike HOL Light's, VG's spec
takes messages of any length.

On x86_64 CPUs with AVX-IFMA and not AVX-512 IFMA, a key loaded from its
bytes verifies on rind's re-encoding of VG's verification, in
`Rind/X86_64/Ed25519AvxIfma.lean`: `ed25519_public_key_new_avx_ifma` states
what `ed25519_public_key_new_ifma` does, assuming `NoCurveIfma` and
`AvxIfma (some t)`, that the AVX-IFMA check returns a token, and rests on
`avx_ifma_ed25519_verify_spec` in `Rind/X86_64/AvxIfmaCurve25519.lean`. Key
pairs there sign and verify on rind's own arithmetic, as the theorems above
state.

AES-128, AES-192, and AES-256 on x86_64 CPUs with AES-NI and aarch64 CPUs
with the crypto extension, from `cipher::Aes` and the header-protection API's
`HeaderProtectionKey` to rind's key expansion and block cipher on the AES
instructions, in `Rind/X86_64/AesCipher.lean`, over each target's
`Rind/<Arch>/AesKey.lean`:

- `aes_new`: a `cipher::Aes` key that is not the algorithm's length is
  refused, and otherwise the key holds FIPS 197's round keys for its bytes,
  as Vale's `key_to_round_keys_LE` lays them out;
- `aes_encrypt_block`: the block becomes Vale's `aes_encrypt_LE` of it under
  the key;
- `aes_header_new`: the same for `aead::quic::AES_128` and `AES_256`, whose
  keys reach `Aes::new` through the dispatch `Rind/X86_64/QuicDispatch.lean`
  models;
- `aes_header_mask`: the mask is RFC 9001's, the first five bytes of that
  cipher of the sample.

Each `AesKey.lean` also proves the decryption key `AesDecKey`, which AES-KW
unwraps with, against FIPS 197's equivalent inverse cipher, which
`Rind/AesInverse.lean` transliterates since Vale's spec only encrypts:

- `dec_key_new_spec`: a key of the algorithm's length holds `KeyExpansionEIC`'s
  round keys, reversed, which `invert_round_keys` computes from the cipher's;
- `hw_decrypt_block_spec`: the block becomes `EqInvCipher` of it under them.

`aesBlock`, `aesHeaderMask`, and `aesBlockDecrypt` are those specs on bytes,
which `#guard`s check against FIPS 197's and RFC 9001's vectors. The theorems
assume `RunsAesHw`, or for a key already made only its entry guard: rind's
CPU-feature checks find AES-NI, or on aarch64 the crypto extension, which no
input affects.

AES-CTR and AES-CBC on aarch64 CPUs with the crypto extension, from
`cipher::AesCtr`, `AesCbcEncryptingKey`, and `AesCbcDecryptingKey` down to
rind's NEON CTR by 8 and CBC on the AES instructions, in
`Rind/Aarch64/AesModesApi.lean` over `Rind/Aarch64/AesModesLow.lean`, against
`Rind/AesModes.lean`'s SP 800-38A modes:

- `aes_ctr_new_spec`: a key that is not the algorithm's length, or a counter
  of no bits or more than 128, is refused, and otherwise the key holds the
  round keys of its bytes and counts over that many low bits;
- `aes_ctr_apply_keystream_spec`: a buffer with more blocks than the
  counter's bits can count is refused unchanged, and otherwise becomes
  SP 800-38A's CTR mode of it from the counter block, incrementing its low
  bits;
- `aes_cbc_encrypting_key_new_spec` and `aes_cbc_decrypting_key_new_spec`:
  the same refusal, and otherwise the cipher's or the inverse cipher's round
  keys;
- `aes_cbc_encrypt_blocks_spec` and `aes_cbc_decrypt_blocks_spec`: a buffer
  that is not whole blocks is refused, and otherwise becomes SP 800-38A's CBC
  encryption or decryption of it. Decryption assumes the buffer is at most
  `isize::MAX` bytes, as Rust bounds every object, so that x86_64's VAES
  routine's buffers fit in the address space;
- `aes_cbc_encrypt_vec_spec`: a `Vec` message always succeeds and becomes
  the CBC encryption of its PKCS#7 padding;
- `aes_cbc_decrypting_key_decrypt_spec`: with the same bound, whole blocks
  decrypt, and the message is returned if the PKCS#7 padding is good;
  otherwise decryption fails with the buffer zeroed, and a buffer of no or
  partial blocks fails unchanged.

On x86_64, `Rind/X86_64/AesModesApi.lean` proves the same over
`Rind/X86_64/AesModesLow.lean`, whose theorems `hw_ctr32_spec`,
`hw_cbc_encrypt_spec`, and `hw_cbc_decrypt_spec` restate rind's HOL Light
theorems of aws-lc's `aes_hw_ctr32_encrypt_blocks` and `aes_hw_cbc_encrypt`,
in `hol-light/x86_64/aes_hw_ctr32_encrypt_blocks.ml` and
`hol-light/x86_64/aes_hw_cbc_encrypt.ml`. `admin/apple-bytes` checks the
Apple build against the Linux objects. With AVX2 and VAES, CTR from
four blocks runs pyca/verified-garbage's `vg_aes_ctr_vaes`, whose theorem
`Rind/X86_64/VgAesCtr.lean`'s `vg_aes_ctr_vaes_spec` restates, splitting each
call where the 32-bit counter wraps; and CBC decryption from sixteen runs
rind's `aes_cbc_decrypt_vaes`, which `Rind/X86_64/AesCbcVaesCorrect.lean`
proves meets `Rind.Spec.Cbc.aesDecryptInvContract` and
`Rind/X86_64/AesCbcVaesFfi.lean` binds to its Rust call. The CPU checks that
pick either path are opaque in `Rind/X86_64/AesModesCpu.lean`, so the theorems
hold on every CPU with AES-NI.

AES key wrap on both targets, from `key_wrap::AesKek` to the block cipher and
its inverse, in `Rind/<Arch>/AesKw.lean`, against `Rind/AesKw.lean`'s SP 800-38F
transliteration, whose `#guard`s check RFC 3394's and RFC 5649's vectors:

- `kek_new_spec`: a key that is not the algorithm's length is refused, and
  otherwise the KEK holds it;
- `kek_wrap_spec` and `kek_unwrap_spec`: KW-AE and KW-AD. A wrap refuses keys
  under two semiblocks, not whole semiblocks, or an output of the wrong
  length; an unwrap refuses input under three semiblocks or not whole
  semiblocks with `DecryptFailed`, and a key buffer of the wrong length with
  `WrongLength`, both leaving the buffer as it was, and returns
  `DecryptFailed` with the buffer zeroed when KW-AD's integrity check fails;
- `kek_wrap_padded_spec` and `kek_unwrap_padded_spec`: KWP-AE and KWP-AD. A
  wrap takes any key of 1 to 2^32 - 1 bytes, aligned or not, into an output of
  the key padded to whole semiblocks plus one, and refuses anything else; an
  unwrap refuses as KW's does from two semiblocks of input, and zeroes the
  buffer when KWP-AD's integrity check fails;
- `kek_wrap_key_spec` and `kek_unwrap_key_spec`: the public `wrap_key` and
  `unwrap_key` run KW's for `Mode::Kw` and KWP's for `Mode::Kwp`, as the
  four above state, and `unwrap_key` returns the unwrapped key.

The unwraps' integrity check rests on the constant-time compares' contracts
(`Rind/X86_64/CtEqual.lean` and `Rind/Aarch64/CtEqualBindings.lean`); the
rest rests on nothing.

AES-128-GCM, AES-192-GCM, and AES-256-GCM on x86_64 CPUs with AES-NI and
PCLMULQDQ, from the AEAD API's `Key` down to HACL*'s Vale AES-GCM routines on
CPUs with AVX and MOVBE but no VAES, and to rind's own by-8 AES-CTR and GHASH
on CPUs without AVX and for what Vale's routines do not take; on CPUs with
VAES, down to rind's copies of BoringSSL's update kernels, with by-8, by-16 on
AVX-512, Vale's routines for short opens without AVX-512, and
verified-garbage's on Zen 5 for the lengths the selector leaves them
(`Rind/X86_64/AesGcmVaes.lean`); in
`Rind/X86_64/AesGcmAead.lean` and, above `AesGcm`, `Rind/X86_64/AesGcmApi.lean`,
which `admin/prove` copies to armv7 without the `Vec<u8>` specialization:

- `aes_gcm_new`: a key that is not the algorithm's length is refused, and
  otherwise the key holds FIPS 197's round keys for its bytes, as Vale's
  `key_to_round_keys_LE` lays them out, and the GHASH key powers Vale's
  `hkeys_reqs_pub` requires of `E_K(0)`, or by-8's table of its first eight
  powers, or, on a VAES tier, the kernel's table made from `E_K(0)` and by-8's;
- `aes_gcm_seal`: AAD of 2^61 bytes or more, or a message past 2^36 - 32
  bytes, is refused with `WrongLength`, the message left as it is; for the
  lengths rind takes, the ciphertext in place and the tag are Vale's
  `gcm_encrypt_LE` of the key, nonce, message, and AAD;
- `aes_gcm_seal_append_tag`: the same, refusal included, for a seal that
  appends the tag to any buffer: the ciphertext lands in the view its `as_mut` gives, and the call
  returns what its `extend` makes of that, handed the tag; and
  `aes_gcm_seal_append_tag_vec`: a `Vec<u8>` with room for the tag becomes
  the ciphertext followed by the tag, through `Rind/Core.lean`'s models of
  std's impls, which view the whole vector and append the tag as
  `extend_from_slice` does;
- `aes_gcm_open_separate_tag` and `aes_gcm_open`: refused past the same
  lengths, the message left as it is, and for the lengths rind takes the
  call succeeds exactly when Vale's `gcm_decrypt_LE` accepts the tag, leaving
  its plaintext in place, and otherwise fails, leaving zeros.

The armv7 copy keeps the generic `aes_gcm_seal_append_tag` theorem, which
requires the caller to prove that the buffer's `extend` succeeds. The
`Vec<u8>` specialization is omitted because the model bounds the resulting
length by `Usize.max` and does not track capacity or the 32-bit
`isize::MAX` limit on allocation size.

Vale's `gcm_encrypt_LE` and `gcm_decrypt_LE` bound the AAD and message under
2^32 bytes, so `Rind/Vale.lean` transliterates them without it. Vale's
routines run seals of 129 bytes and more and AAD and messages under 2^32
bytes (`aes_gcm_encrypt_vale`, `aes_gcm_decrypt_vale` in
`Rind/X86_64/AesGcm.lean`), and by-8 the rest. `aes_gcm_encrypt_spec` and `aes_gcm_decrypt_spec` state
the refusal of AAD of 2^61 bytes or more and messages past 2^36 - 32 bytes
(`WrongLength`, the buffer and tag left as they were) for every tier; Vale's
lengths are under 2^32, so its own two theorems never meet it. `Rind/X86_64/AesGcmBy8.lean`
proves by-8, as `Rind/X86_64/AesGcmModel.lean` models it by hand, is Vale's `gctr_encrypt_LE` and `ghash_LE` without their bound:
its counter is the block's 64-bit halves swapped, which `PADDD` steps as
`inc32` does, its rounds FIPS 197's, and its GHASH the Horner rule on the
padded blocks, with the eight-block loop's sum of descending powers of the
key `Rind/X86_64/GhashClmul.lean` proves equal to it.
`Rind/X86_64/AesGcmClmul.lean` proves `tagged` is `gcm_encrypt_LE` and
`gcm_decrypt_LE` for a 96-bit nonce: the counter block is
`compute_iv_BE`'s, the length block `gcm_hash`'s, and the tag GCTR on the
hash under it, which by-8's `open` compares through `ct_equal`, so the opens
rest on `Rind/X86_64/CtEqual.lean`'s contracts too. AES-192 keys run by-8 on
both tiers, since Vale's routines take only AES-128 and AES-256
(`vale_192_none`). The key
setup is rind's: its AES-NI key expansion and block cipher, which
`Rind/X86_64/AesKey.lean` proves for AES header protection too, and its
PCLMULQDQ GHASH key powers, whose Karatsuba product and reduction
`Rind/Gf128.lean` proves to be Vale's `gf128_mul_rev` of the shifted keys
(`mul_shiftKey1`). Around Vale's routines, the Rust zero-pads the partial
blocks and picks the six-block loop's share, as EverCrypt's proven Low*
wrapper does. It pads them with GHASH's `load_partial` and `store_partial`,
whose overlapping loads and stores `Rind/X86_64/PartialBlock.lean` proves are
the bytes at every length. The theorems assume `RunsAesGcm`: rind's
CPU-feature checks pick Vale's tier (`RunsValeAesGcm`), the SSE tier
(`RunsClmulAesGcm`), or a VAES tier (`RunsVaesAesGcm`), which also holds that
the AVX-512 tier's Zen 5 test and lazy verified-garbage key, opaque functions,
succeed, and the opens that `ct_equal`'s entry guard passes.
`Rind/X86_64/AesGcmVaes.lean` proves `AesGcm::new` on a VAES tier makes the
kernel's table from the hash key, with the PCLMULQDQ powers and Vale's, and
states `encrypt`, `decrypt`, and `tagged_from` there from
`Rind/X86_64/VaesUpdate.lean`'s seals and opens, so `AesGcmAny` covers every
tier too.
`Rind/X86_64/AeadDispatch.lean` models the AEAD API's function pointers
(`Algorithm`'s `expand` and `Expanded`'s `Ops`), and `seal_in_place_append_tag`,
which is generic over its buffer.

On aarch64, AES-GCM is proven from the AEAD API down on CPUs with the
crypto extension, for the AAD below 2^61 bytes and the message lengths the
API takes (up to 2^36 - 32 bytes), with AES-128 and AES-256 keys, and with
AES-192 keys on cores without SHA3. `tagged_from` and `tagged` below it are
proven at every length below 2^61 bytes with the same keys, and on cores with
SHA3 with AES-192 keys only for short messages, which no AEAD theorem states,
since `RunsAesGcm` excludes AES-192 there. Its GHASH key setup and hashing
are proven at every length. `Rind/Aarch64/GhashPmull.lean` proves
that `GhashTable::new` builds the PMULL table of H to H^8, each shifted as
Vale's `shift_key_1` does (`ghash_table_new_spec`), and that `Ghash::add` on
it is the Horner rule on the padded blocks, Vale's `ghash_LE`
(`ghash_add_spec`): its `mul!` is the x86 Karatsuba step with the key's
halves stored swapped, its `reduce!` the same reduction, and its eight-block
loop the same sum of descending powers, the target-independent lemmas shared
in `Rind/GhashSpec.lean`. `Rind/Aarch64/AesGcmModel.lean` models by hand
what Aeneas cannot translate, the NEON transmutes, `Ghash::add`'s slice
chunking, and the one-pass short path with its `Aggregate`, quoting the
Rust. `Rind/Aarch64/AesGcmShort.lean` proves that `short` is Vale's
`gctr_encrypt_LE` from the block after the counter block, and its tag GCTR
from the counter block on `gcm_hash` of the AAD and the ciphertext
(`short_spec`): its counter blocks are `inc32` of the counter block, its
rounds FIPS 197's, `load` and `store` move a partial block's bytes, `KEEP`
masks the keystream past a short ciphertext chunk before it is hashed, and
`Aggregate` is the Horner rule, each group of up to eight blocks multiplied by
descending powers of H and reduced once. `Rind/Aarch64/AesGcm.lean` proves
that the counter block of a 96-bit nonce and of any other IV under 2^61 bytes is
`compute_iv_BE`'s (`counter_block_eq`, `initial_counter_spec`), and that
`tagged_from`, when the AAD's and the message's blocks, each rounded up,
number at most the 15 sealing or 31 opening that `short` takes, is GCTR and
the tag on `gcm_hash` from the counter block it is given
(`tagged_from_short_spec`), so `tagged` with a 96-bit nonce is
`gcm_encrypt_LE` and `gcm_decrypt_LE` (`tagged_seal_short_spec`,
`tagged_open_short_spec`). The lemmas both targets' AES-GCM proofs use are in
`Rind/GcmSpec.lean`. Longer messages run `cipher`, which hands the whole
blocks to one of s2n-bignum's eight stitched AES-GCM kernels, for AES-128 or
AES-256, sealing or opening, on cores with or without SHA3, whose theorems
`Rind/Aarch64/S2nBignum.lean` restates over `Rind/S2nGcm.lean`'s
transliteration of their HOL Light specs. `Rind/S2nGcm.lean` proves those
specs are Vale's: FIPS 197's rounds as s2n-bignum writes them are
`eval_cipher` (`aes128Cipher_eq`, `aes256Cipher_eq`), each counter block's
keystream is `gctr_encrypt_block`'s (`aesCtrBlock_eq`), the bit-reflected
GHASH is `ghash_LE` (`toPoly_nistGhash`), and the POLYVAL table the kernels
read is the PMULL table's (`toPoly_hPower`). `Rind/Aarch64/AesGcmLong.lean`
proves that `stitched` is GCTR and GHASH over the blocks (`stitched_spec`),
that `partial` is `short`'s last chunk (`partial_spec`), so `cipher` is GCTR
from the block after the counter block and GHASH over the AAD and the
ciphertext (`cipher_spec`), and `tagged_from` and `tagged` at every length
below 2^61 bytes are GCTR and the tag on `gcm_hash` (`tagged_from_spec`) and `gcm_encrypt_LE` and
`gcm_decrypt_LE` (`tagged_seal_spec`, `tagged_open_spec`). On the cores
with SHA3, `stitched` runs the `_alt` kernels only after comparing the
blocks' address plus their length with 2^63, as their theorems require, which
the hand model leaves opaque as `KernelBuffersLow`; a pointer tag that sets
bit 63, as Android's heap tags do, runs the four-way kernels, so the proofs
cover either branch. AES-192 past the
short path runs aws-lc's eight-way kernels on cores with SHA3, whose main
loops `Rind/Aarch64/AesGcm8x192Loop.lean` and `AesGcm8x192MainLoop.lean`
prove but whose entry, prepretail, and tails nothing proves yet, and otherwise pyca/verified-garbage's (VG's)
`vg_aes_gcm_{seal,open}_with_powers_aes` behind `seal` and `open`, whose
contracts `Rind/Aarch64/VgAesGcm.lean` restates as three axioms over VG's
own spec (`seal_spec`, `open_spec` in `Rind/Aarch64/AesGcmAead.lean` compose
them with `tagged`'s short path for the messages `vg` leaves to it).
`Rind/VgGcm.lean` proves VG's `Spec.Gcm.encryptWith` and `decryptWith` with
any AES key, a 96-bit IV, and a 16-byte tag are Vale's `gcm_encrypt_LE` and
`gcm_decrypt_LE`: FIPS 197's cipher and key schedule as each states them
(`Rind/VgAes.lean`, which x86_64's AES-CTR and AES-CBC proofs share), SP 800-38D's bit-by-bit product (Algorithm 1) as Vale's polynomial one, and
the counter, length, and padding blocks. `VgKey::new`, which Aeneas cannot
translate, is modelled by hand (`VgCtxOf`, quoting the Rust), and that its
context is VG's `KeyRepr` is proven from the FIPS 197 round keys `HwKeyIs`
holds. The get axiom trusts that `LazyVgKey::get` returns `VgKey::new`'s
context for the key it is asked about, on a cell that is empty or already
holds that key's context (`VgCellFor`), with the powers VG's store wrote.
`GcmReady` carries that
invariant from `AesGcm::new` through `AesGcm`'s clone (`aes_gcm_clone_spec`),
and `RunsAesGcm` holds that making the key cell succeeds and leaves it empty,
and `aes_gcm_clone_spec` takes that its clone keeps the invariant
(`VgCellClones`), facts about opaque functions no axiom pin shows.
`Rind/Aarch64/VgAesGcmCt.lean` restates VG's constant-time theorems of the
three routines, which no theorem about rind's wrappers uses yet;
`admin/ctgrind`'s suppression for VG's open hides every secret-dependent branch report inside it, and
`ct_qemu_aes_gcm_vg` compares its traces under different secrets for each
authentication outcome. `composed`, rind's AES-CTR and
then GHASH over each 128-byte chunk, which AES-192 ran there before and runs
no more past the short path, stays proven:
`Rind/Aarch64/AesGcmComposed.lean` proves it GCTR and GHASH
(`composed_spec`) from `Rind/Aarch64/AesModesLow.lean`'s CTR proof and
`ghash_add_spec`, so `cipher_spec` and the theorems above it take AES-192 on a
table without `eight_way`. `Rind/Aarch64/AesGcmAead.lean` and
`Rind/Aarch64/AesGcmAny.lean` state `AesGcm`'s key setup, `encrypt`,
`decrypt`, `encrypt_any`, and `decrypt_any`, and the AEAD API above them,
refusals included, as x86_64's `AesGcmAead`, `AesGcmApi`, and `AesGcmAny`
do, under `RunsAesGcm alg`: the entry guard
passes, the CPU-feature checks find the crypto extension, and, where they find
SHA3, the key is not AES-192.

`aead::gcm::Key`, which takes an IV of any length and tags of any
`TagLength`, is proven on the same tiers, in `Rind/X86_64/GcmKey.lean`, a
hand model over `AeadDispatch` that quotes `rind/src/aead/gcm.rs`, and on
aarch64 in the copy `admin/prove` makes of it, which passes `RunsAesGcm` the
key's algorithm. Its `new`
for AES-128, AES-192, or AES-256 holds the `aead::Key` for the algorithm,
which refuses a key of another length (`gcm_key_new`). For an IV of 1 to
2^61 - 1 bytes, its `seal_in_place_separate_tag` refuses AAD and messages
past the same lengths, leaving the buffer as it was, and otherwise leaves AES-GCM's ciphertext and returns the
first `tag_len` bytes of its tag (`gcm_key_seal`), and
`seal_in_place_append_tag` returns what its `extend` makes of that, handed
the tag (`gcm_key_seal_append_tag`), and `open_in_place` and
`open_in_place_separate_tag` succeed exactly when the tag is those bytes,
leaving the plaintext, and otherwise fail (`gcm_key_open`,
`gcm_key_open_separate_tag`). Only an authentication failure clears the
ciphertext to zeros; a refusal, of an input shorter than the tag, a
separate tag that is not the key's length, or AAD or a message past GCM's
bounds, leaves the buffer unchanged. SP 800-38D's MSB_t truncation is the first bytes of Vale's tag, which
`gcmDecryptTrunc` compares. A seal under a 12-byte IV runs `aead::Key`'s path
and truncates its tag, and an open runs that path only under a 12-byte IV
with a 16-byte tag; the model's other arms run `AesGcm::encrypt_any` and `decrypt_any`, which
`Rind/X86_64/AesGcmAny.lean` proves: `initial_counter` is `compute_iv_BE`: the
96-bit counter block for a 12-byte IV, and otherwise the GHASH branch,
through by-8's table and the IV's length block, and the
tag's prefix is compared through `ct_equal`. They refuse an empty IV, one of
2^61 bytes or more, and AAD and messages past GCM's bounds with
`WrongLength`, leaving the buffer as it was (`check_gcm_iv_spec`,
`check_gcm_lengths_eq`), and the 96-bit path's theorems and the `gcm::Key`
theorems above both state the same refusal of AAD and messages.
The AVX-512 tier's by-16 AES-CTR and GHASH and its by-8 path are proven in
`Rind/X86_64/AesGcmAvx512.lean`, over `Rind/X86_64/AesGcmModel.lean`'s hand
model of `_cipher_avx512`, `Counter512`, `GhashTableAvx512::add`, `_mul16`,
and `_mul_tail`:

- `cipher_avx512_spec`: `_cipher_avx512` is Vale's `gctr_encrypt_LE` of the
  message from the counter after J0, and folds the padded AAD and ciphertext
  into the hash by the Horner rule, as by-8 does. Each lane of its 512-bit
  counters, round keys, and blocks runs by-8's 128-bit steps, and its last
  chunk of up to 255 bytes runs masked 64-byte loads and stores and
  `_mul_tail`'s sum of descending key powers;
- `avx512_add_spec` (`Rind/X86_64/GhashAvx512.lean`):
  `GhashTableAvx512::add` is the same Horner rule, 16 blocks a step;
- `cipher_avx512_tier`: when dispatch selects either of these paths, `cipher`
  gives the same result, using by-16 from 256 bytes and by-8 below
  (`by8_spec_of`, by-8 over any table whose `Ghash::add` is the Horner rule, `GhashOf`);
- `tagged_from_avx512_spec`: on those paths, `tagged_from` gives
  `tagged_from_spec`'s ciphertext and tag;
- `cipher_avx512_dispatch`: the generated Zen 5 selector composes the
  by-8, by-16, and BoringSSL VAES branches given the VAES wrapper contract.

They take the tier's key powers as hypotheses: `Avx512Powers`, that
`VaesKernel::powers` gives the key's first 16 powers, and `TableFor` of the
`Clmul` view `VaesKernel::low_powers` reads from the last eight. `Rind/X86_64/VaesKey.lean`
proves both at construction. On the AVX2 tier,
`Rind/X86_64/AesGcmClmul.lean` proves the by-8 dispatch and tag below 256
bytes (`tagged_from_avx2_short_spec`). `aes_gcm_encrypt_avx2` and
`aes_gcm_decrypt_avx2` compose the mid-level methods with the BoringSSL
wrapper contract, including the short open branch where `vale_avx2_select`
selects Vale.
`Rind/X86_64/VgAesGcm.lean` composes the prepared verified-garbage
contracts on the Zen 5 VG branch of `encrypt` and `decrypt`
(`aes_gcm_encrypt_vg`, `aes_gcm_decrypt_vg`). `LazyVgKey::get` is opaque, and
the prepare axiom states what it returns only on a cell `VgCellFor` its key:
empty, holding that key's context, or failed, holding the marker the cell
stores when the context could not be allocated
(`Rind/X86_64/VgAesGcmModel.lean`, which quotes the Rust). It returns `None`
on a failed cell and the context on a made one, so a failed cell always
takes BoringSSL's path (`vg_failed_none`, `seal_vg_failed`,
`open_vg_failed`), a made one VG's (`vg_made_some`), and a `None` from an
empty cell the same BoringSSL path;
`VaesReady` carries that invariant from `AesGcm::new`,
taking that `LazyVgKey::with` makes an empty cell (`RunsVaesAesGcm`). The
context `VgKey::new` makes satisfies VG's key contract (`vg_get_key_rounds`),
and VG's AES and GCM specs agree with Vale's (`Rind/VgGcm.lean`'s
`vg.gcm_aes_eq`, `vg.encryptWith_eq`, `vg.decryptWith_eq`).
`Rind/X86_64/VaesCipher.lean` proves the Rust wrapper's continuation from
whole blocks into the AVX2 partial block, and from the empty input case.
Its separate-tag seal and open theorems on AVX2 and AVX-512 take the
BoringSSL updates' GCTR, GHASH, and counter preservation as hypotheses, which
`Rind/X86_64/VaesUpdate.lean` discharges.
`Rind/X86_64/AesGcmAvx2Reduce.lean` proves `hash_last_bulk_ghash`, the
encrypting kernel's final eight-block GHASH step from the supplied
accumulator. `first_bulk_gctr` in `Rind/X86_64/AesGcmAvx2Cipher.lean` proves
the eight-block GCTR store of the initial encrypting batch, and
`first_bulk_advance` proves its pointer and remaining-length updates.
`Rind/X86_64/AesGcmAvx2Rounds.lean` and `AesGcmAvx512Rounds.lean` prove
both widths' counter and key setup after the stack save, their bulk counter
batches, and the initial and tail AES schedule loops for all three key sizes.
`AesGcmAvx512Rounds.tail_rounds` composes counter preparation and the middle
AES rounds for the four lanes of either AVX-512 tail path.
`AesGcmAvx2Rounds` also proves the conditional AES-192 and AES-256 bulk
round prefixes and tail counter setup. `AesGcmAvx2Tail` proves the stores
and final GHASH for one, two, or three remaining blocks. It also proves
the four-block tail's stores, pending GHASH products, and pointer advances.
`Rind/X86_64/AesGcmAvx512Tail.lean` proves the partial-vector masks and
ciphertext store, the masked ciphertext and power loads for GHASH, and the
vector products and reduction shared by the two tails. `partial_vector`
composes those loads with the store and the pending GHASH products.
`Rind/X86_64/AesGcmAvx512Full.lean` proves one whole full tail vector of
either kernel (`full_vector`): the four lanes' last round XORed with the
input and stored, the ciphertext's products with the powers at `r8` added to
the unreduced accumulators, the accumulator in `xmm10` folded into the first
lane and cleared, and the pointer advances and comparison, and one pass of
the full-vector loop from its counter lanes and middle rounds (`full_step`).
`full_passes` runs that loop over every whole vector left: each vector's
AES-CTR output written in place, and each vector's ciphertext products with
its powers summed into the accumulators (`FullPass`).
`Rind/X86_64/AesGcmAvx512Rest.lean` composes either kernel's whole
remainder after the main loop (`rest`): from fewer than 256 bytes, the power
pointer for their blocks, the full-vector loop, the masked last vector
(`partial_run`), and the reduction leave the bytes' AES-CTR output in place
(`cipherMem`) and in `xmm10` GHASH from the accumulator over their blocks,
the last zero-padded (`padBlock`), with the four lanes' products regrouped
by block (`grid`) and each block's power for the blocks left (`tail_ghash`).
`Rind/X86_64/AesGcmAvx512Bulk.lean` splits the interleaved part of both
AVX-512 main loop bodies into its AES rounds and its GHASH, which touch
disjoint registers (`zrun_split`), and proves both (`interleaved_run`): nine
AES rounds on the four counter vectors, and the sixteen-block GHASH from the
supplied accumulator into the first lane of `xmm10`, the steps the encrypting
kernel also runs alone on its last ciphertext (`ghash_last`).
`Rind/X86_64/AesGcmAvx512Loop.lean` composes one whole pass of either main
loop for all three key sizes (`main_body`): the counter vectors, the
key-length round prefix, the interleaved part, and the last round, which
writes the sixteen GCTR blocks over the input, advances both pointers, and
compares the remaining length with 256.
`Rind/X86_64/AesGcmAvx512Passes.lean` runs that pass until fewer than 256
bytes remain (`main_passes`): after `t` passes the first `4 t` vectors hold
their GCTR output, and GHASH has absorbed every vector but, when
encrypting, the last pass's four, which wait in `xmm4` to `xmm7`.
`Rind/X86_64/AesGcmAvx512Main.lean` composes either kernel's bulk phase
from the entry block's result (`dec_bulk`, `enc_bulk`): the loads of the
powers and round keys, the encrypting kernel's first batch and its GHASH of
the last ciphertext (`enc_last`), and the main loop.
`Rind/X86_64/AesGcmAvx512Update.lean` proves both whole AVX-512 kernels from
the call (`update`): the entry block, the bulk phase, the remainder
(`rest`), and the epilogue leave each of the buffer's bytes XORed with GCTR's
keystream from the counter block at `r8`, the accumulator after it GHASH
over the buffer's blocks, the last zero-padded, from its old value, the rest
of memory but the stack slot unchanged, and the registers the System V ABI
makes the callee keep.
`Rind/X86_64/VaesUpdateAbi.lean` proves the common stack save and each
epilogue's accumulator store and stack restore.
`Rind/X86_64/AesGcmAvx2Bulk.lean` proves the interleaved part of both AVX2
kernels' main loop body (`interleaved_ghash`): nine AES rounds on the eight
counter lanes and the GHASH of the four data pairs at `rsi` (encrypting) or
`rdi` (decrypting) from the supplied accumulator, keeping the other registers.
`Rind/X86_64/AesGcmAvx2Loop.lean` composes one whole pass of either main loop
(`loop_body`) for all three key sizes: the counter batch, the key-length
round prefix, the interleaved part, and the last round, which writes the
eight GCTR blocks over the input, advances both pointers, and compares the
remaining length with 128. `Rind/X86_64/AesGcmAvx2Passes.lean` runs that
pass until fewer than 128 bytes remain (`passes`): after `t` passes the
first `t` batches of the buffer hold their GCTR output, the rest their
input, and GHASH has absorbed every batch but, when encrypting, the last.
`first_batch` proves the encrypting kernel's first batch reaches the first
pass's state, GHASH not yet begun. `Rind/X86_64/AesGcmAvx2Main.lean`
composes either kernel's bulk phase from the entry block's result (`bulk`),
and `Rind/X86_64/AesGcmAvx2Rest.lean` the remainder after it (`rest`): four
blocks if at least four remain, then the last one to three, and the
reduction of the products held back. `Rind/X86_64/AesGcmAvx2Update.lean`
proves both whole AVX2 kernels from the call (`update`): the buffer's blocks
become their GCTR output from the counter block at `r8`, the accumulator
after it GHASH over every block from its old value, the rest of memory but
the stack slot is unchanged, and so are the registers the System V ABI makes
the callee keep. `Rind/X86_64/VaesUpdate.lean` restates that theorem and
the AVX-512 one about the Rust model's opaque `VaesKernel.update`
(`avx2_update_spec`, `avx512_update_spec`), proves the wrapper's contract
from each (`avx2_bulk`, `avx512_bulk`), and so both tiers' seal and open with
no hypothesis about the kernels (`aes_gcm_seal_avx2`,
`aes_gcm_open_separate_tag_avx2`, `aes_gcm_seal_avx512`,
`aes_gcm_open_separate_tag_avx512`).
`Rind/S2nGcmAe.lean` proves s2n-bignum's SP 800-38D, `common/gcm.ml`, Vale's:
GCTR from any counter block is `gctr_encrypt_LE`'s blocks (`gctr_eq`), and
`gcm_ae` and `gcm_ad` with a 96-bit IV and whole blocks are `gcm_encrypt_LE`
and `gcm_decrypt_LE` (`gcmAe_eq`, `gcmAd_eq`) for any cipher that is Vale's
AES under the key, as FIPS 197's AES-128 and AES-256 are under s2n-bignum's
key schedules, which are `key_to_round_keys_LE` (`aes128KeyExpansion_eq`,
`aes256KeyExpansion_eq`).

ChaCha20-Poly1305 and XChaCha20-Poly1305, from the AEAD API's `Key` and
`RandomizedNonceKey` down to the target's dispatch,
`low::<arch>::chacha20poly1305`'s `seal` and `open`, in
`Rind/X86_64/ChaCha20Poly1305Api.lean`, which `admin/prove` copies to
aarch64:

- `chacha20_poly1305_new`: a key that is not 32 bytes is refused, and
  otherwise the key holds its bytes;
- `chacha20_poly1305_seal`, `chacha20_poly1305_seal_append_tag`, and
  `chacha20_poly1305_seal_append_tag_vec`: a message past 2^38 - 64 bytes, as
  many as the 32-bit block counter covers from block 1, is refused and left as
  it is, and otherwise the ciphertext and the tag are RFC 8439 section 2.8's;
- `chacha20_poly1305_open_separate_tag` and `chacha20_poly1305_open`: past
  2^38 - 64 bytes the same refusal, and otherwise the call succeeds exactly
  when RFC 8439's tag is the one given, leaving the plaintext in place, and
  otherwise fails, leaving zeros;
- `randomized_nonce_key_new`, `randomized_nonce_key_seal_append_tag_vec`,
  and `randomized_nonce_key_open`: the same for draft-irtf-cfrg-xchacha-03's
  XChaCha20-Poly1305, under the nonce the system's random source fills, whose
  failure the seal returns as `RngFailed`.

HChaCha20, which derives XChaCha20's subkey, runs HACL*'s rounds, which
`hchacha20_spec` proves. The [32-bit portable proof](#32-bit-microcontrollers)
covers the rolled loop and its separate output loop. The x86_64 and
aarch64 theorems assume `Seals` or `Opens` of the message's
length: that the target's `seal` or `open` dispatch computes RFC 8439's AEAD
for a message that long. Each target's `ChaCha20Poly1305.lean` proves those
where a proof covers the one pass, and
`Rind/X86_64/ChaCha20Poly1305Separate.lean` proves them where x86_64 runs the
separate ChaCha20 and Poly1305 passes.

On x86_64, `Rind/X86_64/ChaCha20Poly1305.lean`'s `seals` and `opens` prove
them at every length, assuming `RunsSeal` or `RunsOpen` of that length.
`check_seal` and `check_open` select VG's IFMA routines by CPU features and
[message length](../ALGORITHMS.md#symmetric-cryptography). When the IFMA check
declines VG and the SSE4.1 check passes, `OnePass` assumes that rind's
structured copies of aws-lc's one-pass routines,
each half, compute RFC 8439's AEAD, which no proof covers yet;
`Rind/X86_64/ChaCha20Poly1305Asm.lean` proves the copies constant-time,
`Rind/X86_64/ChaCha20Poly1305Poly.lean` their Poly1305 block step, and
[the ChaCha20-Poly1305 quest](/quest/m1/chacha20-poly1305-x86/aead.md)
owns the rest, on rind's x86_64 model against `Rind/Spec.lean`. When the
IFMA check selects VG for the message length, the proofs use
the axioms `vg_chacha20_poly1305_seal_spec` and
`vg_chacha20_poly1305_open_spec` in `Rind/X86_64/VgChaCha20Poly1305.lean`,
which restate VG's theorems and from which `seal_vg_spec` and
`open_vg_spec` prove the one pass computes RFC 8439's AEAD at every
length, so the theorems earn the ✓ there. VG's open leaves zeros where the
tag is wrong and aws-lc's the plaintext; the `mid` glue zeroes it either way.
CPUs that fail the check and lack SSE4.1 run the separate ChaCha20 and
Poly1305 passes. `Rind/X86_64/ChaCha20Poly1305Separate.lean` proves that glue:
the 32-byte Poly1305 key through `cipher_short_spec` (the counter
`cipher_all_spec` drops), the message through `cipher_all_spec`, and the
Poly1305 calls, scalar and `poly1305_sse2`'s lanes alike, as the hypothesis
`Poly1305Mac`, so it does not earn a ✓.
`seals_separate` and `opens_separate` are `Seals` and `Opens`, and the AEAD
API, XChaCha included, follows. Scalar `add`/`mul`/`full_reduce` and the
SSE2 lanes are not proved here: upstream's `Poly1305Scalar.lean` covers the
scalar code without the lanes ([the quest](/quest/m3/verified/chacha20-poly1305-portable.md)). `AeadDispatch` models
`RandomizedNonceKey`, which reaches the system's random source, and
`Rind/ChaCha20Poly1305Test.lean` checks `Rind/Spec.lean`'s transliterations
against RFC 8439's and draft-irtf-cfrg-xchacha-03's test vectors.

ChaCha20-Poly1305's one pass on aarch64, from
`low::aarch64::chacha20poly1305`'s `seal` and `open` down to
pyca/verified-garbage's SVE2 routines, on CPUs with SVE2, and its NEON
routines, on CPUs without it at the lengths `seal_runs_vg` and
`open_runs_vg` name (`SealsNeon`: 577 to 768 bytes, 897 to 1024, and from
1217; `OpensNeon`: 129 to 256, 449 to 576, 641 to 831, and from 961), in
`Rind/Aarch64/VgChaCha20Poly1305.lean`:

- `chacha20_poly1305_seal_sve2_spec` and `chacha20_poly1305_seal_neon_spec`:
  the data becomes RFC 8439 section 2.8's ciphertext, and the tag is its tag
  over the AAD and it;
- `chacha20_poly1305_open_sve2_spec` and `chacha20_poly1305_open_neon_spec`:
  the result is whether RFC 8439's tag over the AAD and the ciphertext is the
  one given, leaving the plaintext in place if it is and zeros if not.

They rest on the axioms `vg_chacha20_poly1305_seal_sve2_spec`,
`vg_chacha20_poly1305_open_sve2_spec`, `vg_chacha20_poly1305_seal_neon_spec`,
and `vg_chacha20_poly1305_open_neon_spec`, which restate VG's theorems, and
assume the CPU-feature check finds SVE2, or finds none, as the routine needs.
No length bound is needed: VG's spec and `Rind/Spec.lean`'s both wrap the
32-bit block counter, which the AEAD API stops short of.
`Rind/Aarch64/ChaCha20Poly1305.lean` carries them to the AEAD API. CPUs
without SVE2 run rind's structured copy of aws-lc's `chacha20_poly1305_armv8`
at the other lengths, which `Rind/Aarch64/ChaCha20Poly1305Seal.lean` and
`ChaCha20Poly1305Open.lean` prove computes the AEAD, and
`Rind/Aarch64/ChaCha20Poly1305Asm.lean` constant-time; the axioms
`seal_aws_lc_spec` and `open_aws_lc_spec` restate the first two about its
wrappers, and from them `chacha20_poly1305_seal_aws_lc_spec` and
`chacha20_poly1305_open_aws_lc_spec` prove the one pass there, the open
comparing the tag in constant time. `seals` and `opens` are `Seals` and
`Opens` at every length, assuming `RunsChaCha20Poly1305`: the entry guard
admits the call and the SVE2 check returns. The copy's axioms are of the bytes
`admin/prove lean` checks in the Linux build, which `admin/apple-bytes`
checks Apple's build holds in any layout: each `.apple.s` body starts a Mach-O
section of its own, whose alignment keeps its entry 64-byte aligned as on
Linux.

ChaCha20 on x86_64, at every length, from `cipher::ChaCha20` down to
pyca/verified-garbage's AVX2 and AVX-512 VL routines, rind's two-block AVX2
kernel, aws-lc's SSSE3 routine, and HACL*'s rounds, in
`Rind/X86_64/ChaCha20Cipher.lean`:

- `chacha20_apply_keystream`, on any CPU (where `new` picks no VG routine and
  finds SSSE3 it assumes `LinuxBuild`, rind's `x86_64-unknown-linux-gnu` build; an x86_64 Mac's
  SSSE3 routine is Apple's copy, which no proof covers): a buffer that needs more blocks
  than remain before the 32-bit block counter wraps is refused with
  `WrongLength` and left as it is, and otherwise it becomes RFC 8439's
  encryption of it under the key, the block counter, and the nonce.

It rests on the axioms `vg_chacha20_init_spec`,
`vg_chacha20_apply_avx2_spec`, and `vg_chacha20_apply_avx512vl_spec` in
`Rind/X86_64/VgChaCha20.lean`, which restate VG's theorems, and
`chacha20_ctr32_ssse3_4x_spec`, which restates rind's HOL Light proof of
aws-lc's SSSE3 routine, `CHACHA20_CTR32_SSSE3_4X_SUBROUTINE_CORRECT` in
`hol-light/x86_64/chacha20_ctr32_ssse3_4x.ml`, and composes them
as `cipher` does: VG's routines from 256 bytes over the whole buffer, or,
when what follows its last whole 512-byte group is 65 to 255 bytes, over the
groups, and the kernel over that remainder from the block counter past them;
the kernel alone from 65 bytes; and HACL*'s rounds, in rind's loop,
below. `Rind/X86_64/ChaCha20Avx2.lean` proves the kernel, `kernel`, over
`Rind/X86_64/Simd.lean`'s models of the AVX2 intrinsics it calls, which
`admin/prove` tests against the CPU: each double round is RFC 8439's inner
block on both blocks' states at once, and the stored and XORed keystream is
the two blocks'. Where `new` picked no VG routine but found SSSE3 (a CPU
without AVX2, or with AVX2 but not the BMI2 VG needs), `cipher` runs aws-lc's
`ChaCha20_ctr32_ssse3_4x` from 129 bytes, in place, whose HOL Light proof
steps its setup, the four blocks' rounds, each 256-byte group's XOR, and the
tail of fewer than 256 bytes, by induction over the groups.
`chacha20_apply_keystream` assumes `RunsCipher`: the entry guard admits the
call, constructing the VG state succeeds (the model leaves `VgState::uninit`
opaque), the CPU-feature checks return, whatever they find, and, where `new`
picks no VG routine and finds SSSE3, so that `cipher` can run the SSSE3 routine,
rind's build assembled the `x86_64-unknown-linux-gnu` object the HOL Light proof covers
(`LinuxBuild`, which no axiom states). A CPU where either VG feature check returns a token needs no such
premise.

ChaCha20 on aarch64, at every length, from `cipher::ChaCha20` down to
pyca/verified-garbage's NEON and SVE2 routines and rind's NEON code, in
`Rind/Aarch64/ChaCha20Neon.lean`:

- `chacha20_apply_keystream`, on any CPU: a buffer that needs more blocks
  than remain before the 32-bit block counter wraps is refused with
  `WrongLength` and left as it is, and otherwise it becomes RFC 8439's
  encryption of it under the key, the block counter, and the nonce.

It rests on the axioms `vg_chacha20_init_spec`,
`vg_chacha20_apply_neon_spec`, and `vg_chacha20_apply_sve2_spec` in
`Rind/Aarch64/VgChaCha20.lean`, which restate VG's theorems, and composes
them as `cipher` does: VG runs the whole request from 192 to 255 bytes,
from 384 to 415, and from 448 where the SVE2 check finds SVE2, and otherwise
from 512 to 543, from 640 to 655, from 704 to 815, from 896 to 927, and from
960, so no tail resumes on rind's code. Every other request runs rind's NEON code,
whose contract `VgChaCha20.lean` states as `Neon` and `ChaCha20Neon.lean`
proves, `contract`, over `Rind/Aarch64/Neon.lean`'s models of the intrinsics
it calls, which `admin/neon-vectors.rs` tests against the CPU: its
four-block kernel, `core_x4`, holds four blocks' states in sixteen vectors,
one word each, block `i`'s in lane `i`, so each double round is RFC 8439's
inner block on all four at once, and its transpose and stores XOR each
block's keystream into its 64 bytes; `cipher_neon` runs it over each
256-byte group, then cifra's one-block `core`, whose loop on sixteen words in
general-purpose registers is the double round and whose stores write the
block's keystream, over the tail.
`chacha20_apply_keystream` assumes `RunsCipher`: the entry guard admits the
call, constructing the VG state succeeds, and the SVE2 check returns.

RSASSA-PKCS1-v1_5 and RSASSA-PSS verification with SHA-256 on x86_64, from
the signature API's `rsa::PublicKey` to the Montgomery products, in
`Rind/X86_64/RsaDispatch.lean`, against RFC 8017 as `Rind/Rsa.lean`
transliterates it:

- `rsa_signature_new_load_spec`, `rsa_signature_from_spki_load_spec`:
  `PublicKey::new` and `PublicKey::from_spki` in full, as `rsaLoadDer`
  states: refused unless `pkcs1Components` or `spkiComponents` decodes the
  DER, then refused only if the modulus N and exponent E it holds fail
  `KeyOk` or E takes more than eight bytes, and otherwise the key (N, E), of
  1017 to 8192 bits, which meets `KeyOk` with E in at most eight bytes, as
  `ecLoadDer` states EC keys' loading above;
  `rsa_signature_new_spec` and `rsa_signature_from_spki_spec` state the key
  alone;
- `rsa_signature_from_components_spec`: the same for a key
  `PublicKey::from_components` returns, with N and E its components read
  big-endian;
- `rsa_pkcs1_sha256_verify_spec`, `rsa_pss_sha256_verify_spec`: such a key's
  `verify` with `verify::PKCS1_SHA256` or `verify::PSS_SHA256` refuses the
  key if N is under 2048 bits, and otherwise accepts exactly the signatures
  RSASSA-PKCS1-V1_5-VERIFY accepts under (N, E) with SHA-256's
  `DigestInfo`, or RSASSA-PSS-VERIFY with MGF1-SHA-256 and a 32-byte salt;
- `rsa2048_mont_products`: on a CPU with BMI2 and ADX, a 2048-bit modulus's
  Montgomery products, s2n-bignum's Karatsuba routines and Montgomery
  reduction, return their results.

Below the API, `Rind/X86_64/RsaKey.lean` proves key loading
(`from_components_spec`): components with no leading zero byte, an odd
modulus of 1017 to 8192 bits, and an odd exponent from 3 to below 2^33 load,
and a loaded key holds them, with an odd modulus of 1017 to 8192 bits, an
odd exponent from 3 to below 2^33 in at most eight bytes, R^2 mod N, and
s2n-bignum's `bignum_negmodinv`'s -N^-1 mod 2^64. R^2 mod N is
`pub_montifier`'s, or, for a modulus of a multiple of four words whose top
bit is set on a CPU with BMI2 and ADX,
pyca/verified-garbage's `vg_rsa_public_precompute_adx`'s, through the axiom
`Rind/X86_64/VgRsa.lean` restates from that project's Lean proof.
`Rind/X86_64/RsaPublic.lean` proves the public operation's square-and-multiply,
`Rind/X86_64/RsaIfma.lean` the public operation (`public_op_spec`), which
runs pyca/verified-garbage's AVX-512 IFMA routine for the exponent 65537 and
2048-, 3072-, and 4096-bit moduli on a CPU with it, through the axiom
`Rind/X86_64/VgRsa.lean` restates from that project's Lean proof, and its
form on bytes that verification calls (`public_op_bytes_spec`),
`Rind/X86_64/RsaBytes.lean` the conversions between
bytes and words, and `Rind/X86_64/{RsaVerify,RsaPss}.lean`
EMSA-PKCS1-v1_5's encoding check and EMSA-PSS-VERIFY. A key encodes its
PKCS#1 DER on first use, not at load, so no loader runs the ASN.1 encoder,
which the translation leaves opaque. The loaders assume
that the entry guard holds and `Runs`, and each `verify`
theorem `Runs`, `Sha256Blocks`, messages of at most `maxInput` bytes, and
`MontProducts k`, that `low::x86_64::mont`'s products
return their results at the modulus's width of k words, and
`IfmaCheckReturns`, that the CPU check for AVX-512 IFMA returns.
`Rind/X86_64/RsaMont.lean`'s `karatsuba_products` proves it at 16 and 32
words with BMI2 and ADX from s2n-bignum's theorems. Given the result of
`HaveBmi2Adx.check`, `mont_products` covers every width under `MontArgs`,
assuming `LinuxBuild` only when that check finds both features. The fallback
`nohw_spec` restates rind's HOL Light proof of `bn_mul_mont_nohw`. The
four- and eight-way specs use wrapper axioms generated from the Lean
theorems in `Mul4xProof.lean`, `Mulx4xProof.lean`, `Sqrx8xInternal.lean`,
and `Sqr8xInternal.lean`. `admin/apple-bytes` verifies all these routines
except `bn_mulx4x_mont`, whose Apple object carries an attribution string
after the return that the Linux object lacks.
`MontArgs` bounds all widths below `2^29` words, the most
`bn_mulx4x_mont` and `bn_sqrx8x_mont` take.
`PublicKey::verify` reaches each algorithm's verification through a function
pointer, and a key keeps its encoding in a `WaitOnce`, which
`Rind/X86_64/RsaDispatch.lean` models for these two algorithms and for key
loading, a load leaving the cell empty. On aarch64 Linux and macOS,
`Rind/Aarch64/RsaMont.lean`'s `mont_products` proves the Montgomery
products for `MontArgs`'s inputs from the axiom restating
`BN_MUL_MONT_SUBROUTINE_CORRECT`. The aarch64 end-to-end RSA proofs remain
tracked by the `rsa-aarch64-end-to-end` quest.

RSA's private operation on x86_64, in `Rind/X86_64/RsaPrivate.lean`:
`private_op_spec` proves that `RsaPrivateKey::private_op` refuses with
`WrongLength` a c not below N, and otherwise returns RSASP1 of c in its CRT
form, `rsasp1Crt` in `Rind/Rsa.lean`, which raised to E modulo N is c, or
refuses with `Fault` where it is not. It holds for a key meeting `PrivKeyInv`,
the values `RsaPrivateKey::new` computes, on a CPU with BMI2 and ADX, given
`MontProducts` at the modulus's width. Where the key set
pyca/verified-garbage's AVX-512 IFMA CRT up, the CRT is VG's, through the
axiom `ifma_crt_spec`, which `Rind/X86_64/VgRsa.lean` restates from that
project's Lean proof; otherwise it is rind's, with primes of 16 or 32 words,
where aws-lc's dual RSAZ does not run (`NoRsazPair`), given `MontProducts` at
the primes' width. `private_op_rsa2048_spec` discharges the products, by
s2n-bignum's Karatsuba routines at 16 and 32 words, and the dual RSAZ for
RSA-2048; RSA-4096's fault check's products at its 64-word modulus follow
from `mont_products` given that `HaveBmi2Adx.check` returns, and
`LinuxBuild` if it finds BMI2 and ADX. Composing those products
with `private_op_spec` remains open. `Rind/X86_64/RsaExp.lean` proves
`mont_exp`'s fixed-window exponentiation on that path, and
`Rind/X86_64/RsaGather.lean` its table gather on both paths `HaveAvx2::check`
picks, over `Rind/X86_64/GatherModel.lean`'s hand model of the AVX2 one.
`Rind/X86_64/RsaPrivKey.lean`'s `rsa_private_key_new_spec` proves that
`RsaPrivateKey::new` accepts exactly `PrivKeyOk` and returns a key meeting
`PrivKeyInv` that holds the supplied components (`PrivKeyLoaded`).
The public key must meet `KeyOk`, with the modulus at least 2047 bits.
Both primes must be odd, p of 1017 to 4096 bits (128 to 512 bytes), q of
2 to 4096 bits, and d of at most 8192 bits. The components must meet
RFC 8017's `CrtRelations`, which imply the reduced exponents and inverse
fit their primes. Primality is unchecked. Unequal widths work because the
exponent checks use each prime's own width and the CRT uses the wider one.
Where
`IfmaCrt::new` sets VG's CRT up, its values are
`VG.Spec.Rsa.privatePrecompute`'s (`IfmaCrtInv`). It holds given that
`HaveAvx512ForRsa`'s CPU check returns, for AVX-512 IFMA
(`IfmaCheckReturns`), and `MontProducts` at the wider prime's
width. Below it, the file proves
`exponents_agree` and the `PosInt` routines key loading runs, among them
`fit` and `reduce_even`.

RSA key pairs loaded on x86_64, in `Rind/X86_64/RsaLoad.lean`:
`rsa_key_pair_from_pkcs8_spec` and `rsa_key_pair_from_pkcs1_spec` prove
that `KeyPair::from_pkcs8` and `from_pkcs1`, as `RsaDispatch.lean` models
them over the translated `SigningKey::from_pkcs8_der`, `from_pkcs1_der`, and
`SigningKey::public_key`, return and load exactly when `pkcs8PrivateComponents` or `privateComponents`
respectively decodes the DER and the decoded integers meet `CanLoad`
(`KeyPairLoad`). The exponent must occupy at most eight bytes, and the
big-endian values must meet `PrivKeyOk`. The returned key pair holds those
integers, with its own public key (N, E) (`RsaKeyPairOfV`).
`rsa_key_pair_from_components_spec` also identifies the key pair when
`KeyPair::from_components` succeeds. Below them, `signing_key_from_unsigned_spec`,
`signing_key_from_components_spec`, `signing_key_from_pkcs8_der_spec`, and
`signing_key_from_pkcs1_der_spec` prove `SigningKey`'s loaders, over
`from_secret_bytes_any_spec` and `posint_from_bytes_any_spec`, which read
integers of any length, given `MontProducts` at the wider prime's width.
They assume `Runs`, the entry guard, and `IfmaCheckReturns`; the DER key
pairs' theorems assume `LinuxBuild` for `bn_mulx4x_mont` when the CPU has
BMI2 and ADX. This and `Runs` give `MontProducts` at every width through
`mont_products`.
`rsa2048_key_pair_from_pkcs1_spec` and `rsa2048_key_pair_from_pkcs8_spec`
drop `LinuxBuild` for DER whose decoded primes have 1024 bits, on a CPU
with BMI2 and ADX, whose products at their 16 words are s2n-bignum's Karatsuba routines.

RSASSA-PKCS1-v1_5 and RSASSA-PSS signing with SHA-256 on x86_64, from the
signature API's `rsa::KeyPair` to the private operation, in
`Rind/X86_64/RsaDispatch.lean` over `Rind/X86_64/RsaSign.lean`, against RFC
8017 as `Rind/Rsa.lean` transliterates it:

- `rsa_pkcs1_sha256_sign_spec`, `rsa_pss_sha256_sign_spec`: a key pair
  meeting `RsaKeyPairOf`, as the loaders above return, `sign`s with
  `sign::PKCS1_SHA256` to RSASSA-PKCS1-V1_5-SIGN with SHA-256's
  `DigestInfo`, and with `sign::PSS_SHA256` to RSASSA-PSS-SIGN with
  MGF1-SHA-256 and a 32-byte salt the system random source drew, both with
  RSASP1 by the CRT, whose result raised to `e` modulo `n` the private
  operation's fault check found to be the encoded message's representative,
  or refuses with `Fault` where that check fails, which two primes rule out,
  or, for PSS, with `RngFailed` where the draw fails;
- `rsa2048_pkcs1_sha256_sign_spec`, `rsa2048_pss_sha256_sign_spec`: the same
  for RSA-2048 with primes of 1024 bits on a CPU with BMI2 and ADX, its
  products s2n-bignum's Karatsuba routines at 16 and 32 words.

`PubKeyInv` equates the reconstructed modulus's bit length with the stored
bit length that determines the PSS encoding width. Signing uses the PKCS#1
v1.5 encoding proof shared with verification and proves EMSA-PSS-ENCODE
(`encode_pss_sig_spec`), over any hash meeting `HashSpec` and any random
source whose draws return, with the salt it drew, which the functional spec
leaves out. The signing theorems assume `Runs`, `Sha256Blocks`, messages of
at most `maxInput` bytes, and `IfmaCheckReturns`, and, as `private_op_spec`
does, `MontProducts` at the modulus's width and, where rind's CRT runs, at
the primes' with `NoRsazPair`; PSS's also `Fills`, that the system random
source returns. A key pair `KeyPair::generate` returns is not covered yet:
key generation's proof is [its quest's](/quest/m1/rsa-sign.md) last
item. `KeyPair::sign` reaches each algorithm through a function pointer and
writes the signature with `Buffer::write`, which
`Rind/X86_64/RsaDispatch.lean` models for these two algorithms.

`admin/prove` fails if a hand model's quote no longer matches the source, if
the source names `Ops`, builds a `Masker`, or writes its `mask` outside the
dispatch models' quotes, if it builds a digest `Algorithm` outside
`DigestAlgorithm.lean`'s, or if `signature/ecdsa.rs` mentions `Key::` or
`EcdsaKey::`, clones a `Key`, builds a `VerifyOps`, `EcdsaOps`, or
`EcdsaPair`, or reads an `ops` outside `EcdsaDispatch.lean`'s. RSA's two
statics are built wholly by quoted code.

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
- x86_64, in `Rind/X86_64/PanicFree.lean`: EC agreement and ECDSA keys from
  PKCS#8 and SEC 1 on P-256, P-384, and P-521; ECDSA public keys and fixed
  and DER verification under them; Ed25519 public keys and verification under
  them on every CPU tier; X25519 and NIST ECDH with any peer key; RSA public
  keys from PKCS#1 and SPKI with PKCS#1 v1.5 and PSS SHA-256 verification
  under them, and RSA key pairs from PKCS#8 and PKCS#1; AES-GCM, GCM
  (including its custom-IV separate-tag open), ChaCha20-Poly1305, and
  XChaCha20-Poly1305 opening, and AES-KW and KWP unwrapping; ML-KEM
  ciphertexts, encapsulation and decapsulation keys, and decapsulation;
  X-Wing ciphertexts, encapsulation keys, and decapsulation, over
  `XWingModel`'s abstract ML-KEM-768, whose `from_bytes` and decapsulation
  returning are hypotheses until
  `quest/m2/verified/aeneas-fn-pointers.md` lands; ML-DSA public
  keys, alone and from SPKI, verification, and expanded secret keys; and
  SLH-DSA verification; `Rind/X86_64/XWingApi.lean` adds X-Wing's seed
  import, encapsulation keys, and decapsulation over the concrete ML-KEM-768
  on every CPU tier;
- aarch64: `admin/prove` writes x86_64's file without its RSA and AVX-512
  IFMA sections, which aarch64 has no proof of yet, and its copy of
  `XWingApi.lean` gives X-Wing's with and without SHA-3;
- the portable backend: none while its RSA proofs are parked, with
  `parked/Rind/Portable/PanicFree.lean` (RSA public keys and their SHA-256
  verification) beside them;
- armv7, in `Rind/Armv7/PanicFree.lean`: X25519 agreement, Ed25519 public
  keys and verification, and AES-GCM, GCM, ChaCha20-Poly1305, and
  XChaCha20-Poly1305 opening.

Not covered yet, since no theorem states the entry point:
`rind::KeyPair::from_pkcs8`, RSA-OAEP, the Ed25519, ECDSA, and SLH-DSA
SPKI and PKCS#8 wrappers, ML-DSA's PKCS#8 wrapper, X25519's PKCS#8 loading, RSA and ECDSA
verification with the digests no theorem models, HPKE, and aarch64's RSA.

## The portable backend

`admin/prove` translates the portable backend too, under `--cfg
rind_portable`, the cfg CI's portable jobs build with, on x86_64, into
`Rind/Portable/`: the hash, HMAC, KDF, and header-protection paths, down to
the SHA-2 block functions, and ML-KEM and the SHA-3 sponge, down to the
Keccak-f above. None of that Rust picks by CPU, and Aeneas's `usize` is either width, so the theorems hold on
every target the backend builds for, but the two SHA-2 bodies 32-bit
microcontrollers run instead, which
[the next section](#32-bit-microcontrollers) proves. The
x86_64 proofs of SHA-256's padding, the SHA-512 family, HMAC's keyed states,
the digest, HMAC, HKDF, and PBKDF2 APIs, ChaCha20 header protection, the
SHA-3 sponge, and ML-KEM are written for it with the target renamed, as for aarch64, over what differs.

RSA verification has no proof here for now. Its Montgomery products' row
`mul_add` issues four products a block before their carry chain, which
measured portable RSA at 0.78 to 0.93 of aws-lc's C time against 0.85 to 0.97
for the one-limb loop, and `Mont.lean`'s `mul_add_spec` covers only that
loop. So `Mont.lean`, `Bignum.lean`, and `RsaMont.lean`, below, are parked in
`proofs/parked/Rind/Portable/`, outside the `Rind` library's glob, which no
build reads, and `admin/prove` no longer writes the x86_64 RSA verification
proofs to `Rind/Portable/` (they lost the sections marked as x86_64's alone
and gained the lines marked as the portable backend's).
[Its quest](/quest/m1/rsa-verify-portable-four-product.md) reproves
`mul_add` over the blocks and brings them back:

- `Rind/Portable/Sha256Compress.lean` and `Rind/Portable/Sha512Compress.lean`:
  SHA-256's and SHA-512's block functions, `low::generic::sha256` and
  `low::generic::sha512`, aws-lc's C in Rust, compute FIPS 180-4's
  compression of each whole block in turn. Each round and schedule step is a
  function the unrolled passes call with the working variables renamed, so
  one lemma covers every round, and `Window` says which pass's word each slot
  of the sixteen-word schedule window holds.
- `Rind/Portable/Sha512Entry.lean`: `RunsSha512`, which assumes only the
  entry checks, as no dispatch picks a routine, and states SHA-512's block
  function's theorem in the form the SHA-512 proof takes it.
- `Rind/Portable/ShaBlocks.lean`: `Sha256Blocks` and `Sha1Blocks`, the entry
  checks, and for SHA-1 the contract of its block function,
  `low::generic::sha1`, which no proof covers here.
- `Rind/Portable/Compare.lean` and `Rind/Portable/CtEqual.lean`: the
  constant-time compares behind ML-KEM implicit rejection, `hmac::verify`,
  and `pbkdf2::Secret::verify`,
  Rust here, read through raw pointers and `black_box`, so modelled by hand
  and proven, where x86_64 and aarch64 take HOL Light's theorems as axioms.
- `parked/Rind/Portable/Mont.lean`, parked: `low::generic::mont`'s routines on 64-bit
  limbs, each against `Nat` arithmetic: CIOS's interleaved loop, the
  schoolbook passes and Karatsuba's split of products and squares, with
  their scratch bounds as recursive functions checked at 128 limbs, and
  `redc`'s reduction with its final conditional subtraction.
- `parked/Rind/Portable/RsaMont.lean`, parked: `mont_mul` and `mont_sqr` return
  `MontResult` at every width to 128 words, so `mont_products` discharges
  the `MontProducts` hypothesis RSA's theorems take, and `Runs`, the entry
  checks, in place of x86_64's CPU checks.
- `Rind/Portable/Entry.lean` gives RSA and ML-KEM their entry checks (`Runs`).
- `Rind/Portable/MlKemLayout.lean` connects the portable translation of
  `low::generic::{mlkem, mlkem_poly}` to the shared construction. Its
  NTTs keep FIPS 203 order and its sampler runs four lanes at every rank.
  `Rind/Portable/MlKem.lean` proves both translated VG probes return no
  token even at rank three. This discharges `MlKemApi`'s CPU checks and
  the condition encapsulation key parsing still places on VG's dispatch,
  the only one its statements keep. Key generation,
  key parsing, encapsulation and decapsulation therefore need no assumption
  that `SampleNTT` terminates. Invalid encodings fail before sampling.
- `parked/Rind/Portable/Bignum.lean`, parked: `low::generic::bignum`'s comparison, bit
  length, and `-n⁻¹ mod 2^64` by Newton's iteration, proven in the shapes of
  x86_64's s2n-bignum axioms.

`Rind/Portable/HashAxioms.lean` and `Rind/Portable/Axioms.lean` check the
axioms each theorem rests on: none beyond Lean's own.

The [32-bit microcontroller proofs](#32-bit-microcontrollers) cover the
ESP32-S3 AEADs separately. These quests cover the remaining portable
operations and the code they share with other targets.

- [X-Wing](/quest/m3/verified/xwing-portable.md) over ML-KEM-768 and X25519.
- ChaCha20-Poly1305:
  [Graviola's Poly1305 and the separate-pass glue](/quest/m3/verified/chacha20-poly1305-portable.md).
  On x86_64 the glue is `Rind/X86_64/ChaCha20Poly1305Separate.lean`: ChaCha20
  of both calls is `cipher_short_spec` and `cipher_all_spec`, and Poly1305 is
  the hypothesis `Poly1305Mac`, so there is no ✓. Graviola's scalar Poly1305
  and `poly1305_sse2::blocks`, which hashes runs of eight or more blocks, remain open.
- AES and AES-GCM: rind's `aes_nohw.c` and `gcm_nohw.c` ports, in
  [x86_64 without AES-NI](/quest/m3/verified/x86-no-aesni.md), whose source
  `Rind/Armv7/` proves in 32-bit words;
- X25519: [its own quest](/quest/m3/verified/x25519-portable.md), over armv7's
  proof and its dalek axioms;
- Ed25519: armv7's proof, `Rind/Armv7/Ed25519.lean`, over the same dalek
  axioms, which this translation can take as X25519's quest does;
- P-256, P-384, and P-521: [armv7's NIST curves](/quest/m3/verified-armv7/nist-curves.md),
  whose point arithmetic `low/generic/limb64.rs` builds again over
  fiat-crypto's 64-bit field and scalar arithmetic;
- RSA: [verification over the four-product `mul_add`](/quest/m1/rsa-verify-portable-four-product.md),
  [signing](/quest/m1/rsa-sign.md), over the same products, and
  [verification on 32-bit limbs](/quest/m3/verified/rsa-portable-limb32.md);
- SHA-1: `low::generic::sha1`, the block function `Sha1Blocks` stands for
  here, in [SHA-1's quest](/quest/m3/verified/sha1.md).

[The re-audit](/quest/m2/verified/re-audit.md) plans whatever still lacks a
proof after those.

## 32-bit microcontrollers

On 32-bit microcontrollers, ESP-IDF or no OS, the portable backend runs two
SHA-2 bodies of its own for their small instruction caches: SHA-384/512's
rolled loop, `low::generic::sha512_rolled`, and on ESP-IDF Xtensa SHA-256's
sixteen-round body in IRAM, `low/portable/sha256_iram.rs`. `admin/prove`
translates them into `Rind/Mcu/` from a second portable build, for
`armv7a-none-eabi`, a 32-bit no-OS target, so the cfgs pick the rolled
SHA-512 as they do on every such target. Charon cannot build an Xtensa
target without Espressif's toolchain, so that build forces the IRAM
SHA-256's cfg, `rind_sha256_iram`, which `build.rs` sets on ESP-IDF Xtensa
alone: the dispatch the translation reads is the one that target compiles.
The same build selects `rind_poly1305_32` and `rind_poly1305_split` to
translate the ESP32-S3 path. Xtensa splits each Poly1305 column into two
32-bit sums and loads aligned blocks as words. Other targets use 64-bit
sums when they force `rind_poly1305_32`. The shared portable proofs run
on this translation with their namespace renamed.

- `Rind/Mcu/ChaCha20Cipher.lean` proves the portable cipher for any slice
  length, including the counter update after a partial block. It uses the
  same single-block loop proof as scalar x86_64.
- `Rind/Mcu/HChaCha20.lean` proves the ten rolled double rounds, output
  words and XChaCha20 subkey and nonce.
- `Rind/Mcu/Poly1305Model.lean` takes `Rind/Hide.lean`'s model of the
  empty assembly barrier, the identity, and models the raw pointer cast as
  little-endian loads with an unknown alignment. Aeneas identifies slices by value. The block proof handles
  both results of the alignment check independently for each call, so it
  also applies when identical inputs have different addresses.
  `admin/prove` checks the cast's Rust excerpt against the source.
- `Poly1305Radix` proves the split-product bounds and carry chain modulo
  2^130 − 5. `Poly1305Split` and `Poly1305Block` connect the translated
  multiplications, carries, and debug checks to that arithmetic.
  `Poly1305Words` and `Poly1305Tag` cover the key masks, reduction,
  packing, and addition of the pad modulo 2^128.
- `Poly1305Blocks` proves that the byte and word loops process the same
  blocks. `Poly1305Stream` tracks a prefix of whole blocks and a suffix
  of fewer than sixteen bytes across arbitrary updates. The sum of the
  lengths need not fit in a machine word. A short final block holds its
  own one byte. A full block gets the extra bit from the high limb.
- `ChaCha20Poly1305` connects the six calls on the AAD, ciphertext, their
  padding and their lengths to RFC 8439's MAC input. The one-time key
  comes from block zero and the message starts at block one.
- `ChaCha20Poly1305Api` covers key setup, seal and open for both AEADs,
  including rejection and wiping on a bad tag. It uses the same models
  of dispatch and buffer extension as armv7. A message fits in a 32-bit
  slice. For `RandomizedNonceKey`, the generic seal theorem assumes the
  buffer can append the tag. The `Vec<u8>` theorem bounds the final length
  by 2^30 so even doubling its old capacity fits in `isize`. The random
  source can also fail, leaving the buffer untouched.
- `Rind/Mcu/Sha512Rolled.lean`: the rolled block function computes
  FIPS 180-4's compression of each whole block in turn. `Last16` says the
  sixteen-word window holds the sixteen schedule words before the round,
  wherever the loop is. Its sums go through `low::generic::sum64::Sum64`,
  which this build resolves to `Wide`, a `wrapping_add`. Xtensa resolves it
  to `Split`, `u32` lanes with no branch on a carry, which no proof covers:
  the host tests check it against `Wide` on edge and random operands, and
  run both SHA-512 bodies over it.
- `Rind/Mcu/Sha256Iram.lean`: the IRAM body computes FIPS 180-4's
  compression of each whole block in turn, with the same window invariant
  over its sixteen unrolled rounds and three passes of its schedule body.
  Its rotates and block load are Xtensa `asm!`, which Aeneas does not read:
  the translation, like the host tests, takes the Rust each block stands in
  for, so the ✓ trusts those few instructions to compute what that Rust
  does. `admin/esp32s3-sha256-layout` checks the body's placement and the
  instruction pattern of each block, not that a block computes what its
  Rust does, which stays an assumption.
- `Rind/Mcu/Sha256IramModel.lean`: the hand model of the body's raw-pointer
  cursors over the round constants and the blocks, and of its window of
  uninitialised words. Each model fails where the Rust would be undefined,
  so the proof that the body succeeds shows it keeps their safety contracts.
- `Rind/Mcu/ShaBlocks.lean` and `Rind/Mcu/Sha512Entry.lean`: the portable
  files of those names over these bodies' theorems.

`Rind/Sha2Rounds.lean` holds the round, schedule, and compression lemmas
these proofs share with the portable backend's. `Rind/Mcu/HashAxioms.lean`
and `Rind/Mcu/Axioms.lean` check each theorem's axioms. The hashes and
ChaCha20 use Lean's own. Poly1305 and the AEADs also use `bv_decide`'s
compiled LRAT checker. Only the ESP32-S3 selects this Poly1305 in a
shipping 32-bit build. The other targets' test-only 64-bit sums and
16-bit multiplies are outside this translation. The portable benchmark
tier covers other Poly1305 implementations, so it cannot carry this ✓.

## Layout

- `hol-light/<arch>/`: rind's HOL Light proofs, one file per routine, on
  rind's fork of s2n-bignum in `thirdparty/s2n-bignum`. Shared specs and
  tactics that supplement the fork's `common/` live in `hol-light/common/`.
- `verified-garbage/VerifiedGarbage/`: VG's ISA models, the `Spec` modules
  its theorems state, and the memory lemmas (`Proof/Framework/`) rind's
  proofs of BoringSSL's AES-GCM update kernels use, copied;
  `verified-garbage/RindIsa/`, rind's extension of them and its programs,
  with `rind-asm`; and `verified-garbage/Cosim/`, the cosimulation of both,
  which [verified-garbage's models](#verified-garbages-models) describes.
- `curve25519-dalek/`: BAIF's curve25519-dalek specs, copied, which
  [curve25519-dalek's proofs](#curve25519-daleks-proofs) describes.
- `Rind/<Arch>/{Types,Funs}.lean`: Aeneas's translation, which `admin/prove`
  writes and git ignores, and `Rind/<Arch>/{Kdf,MlKem}/{Types,Funs}.lean`, the
  passes it translates on their own.
- `Rind/<Arch>/{Types,Funs}External.lean`, `Rind/Core.lean`, and
  `Rind/CoreLittleEndian.lean`: what the translation leaves opaque and the
  models of standard-library items Aeneas's library lacks.
- `Rind/Der/`: the translation of DER signatures' and key containers'
  decoding, which every target's links, what it leaves opaque, and its
  proofs, `EcdsaSig.lean`, `Oid.lean`, and `Keys.lean`.
- `Rind/Argon2/`: the shared x86_64 and aarch64 translation in the generated
  `{Types,Funs}.lean`, the hand models of the memory wrapper, kernel, and
  seed hash in `{Types,Funs}External.lean`, the trusted RFC reference-area
  spec in `Spec.lean`, the trusted `Holds` and `Legal` that `traversal_spec`
  states its claim with, in `TraversalSpec.lean`, and the initialized prefixes and their
  lemmas in `Memory.lean`. `Indexing.lean` proves the extracted arithmetic,
  `Caller.lean` connects selection to the compression preconditions,
  `Traversal.lean` runs the translated traversal against the memory model,
  and `Axioms.lean` checks their axiom dependencies.
- `Rind/<Arch>/S2nBignum.lean`, `Rind/<Arch>/AwsLc.lean`, and
  `Rind/X86_64/ValeAesGcm.lean`: s2n-bignum's, aws-lc-verification's, and
  Vale's theorems, restated as axioms about the routines' Rust wrappers.
  The AWS and Vale docstrings quote [pinned upstream excerpts](upstream-statements/README.md).
- `Rind/X86_64/Simd.lean`: models of the x86_64 intrinsics rind's AES,
  AES-GCM setup, partial blocks, by-8 and by-16 kernels, point select,
  two-block ChaCha20 kernel, multi-way Keccak kernels, eight-way ML-KEM
  sampler, and Ed25519 AVX2 multiplication call;
  `Rind/X86_64/AesGcmModel.lean`: a hand model, over those intrinsics, of its
  PCLMULQDQ GHASH, by-8 AES-GCM, and AVX-512 by-16 AES-GCM, whose raw
  pointers, `transmute` constants, `as_chunks`, and zipped iterators Aeneas
  cannot translate; `Rind/X86_64/Avx512Vectors.lean`, the vectors
  `admin/avx512-vectors.rs` tests the AVX-512, VAES, and VPCLMULQDQ models
  with; `Rind/X86_64/Lanes512.lean`, those intrinsics lane by lane;
  `Rind/X86_64/PointSelectModel.lean`, of its AVX2 and SSE2 point selects,
  whose raw-pointer loads and `as_chunks` Aeneas cannot translate, and
  `Rind/X86_64/PointSelect.lean`, their proofs; `Rind/X86_64/GatherModel.lean`,
  of RSA's AVX2 table gather, whose raw-pointer loads, `chunks_mut`, and
  const generic picked by each block's length Aeneas cannot translate;
  `Rind/Aarch64/Neon.lean`, of the aarch64 intrinsics rind's AES, point
  select, and ChaCha20 call, `Rind/Aarch64/ChaCha20NeonModel.lean`, of the
  transmutes its NEON ChaCha20 builds and stores vectors with, which Aeneas
  cannot translate, `Rind/Aarch64/NeonVectors.lean`, the vectors
  `admin/neon-vectors.rs` tests them with, `Rind/Aarch64/PointSelectModel.lean`,
  a hand model of its NEON point select, and `Rind/Aarch64/PointSelect.lean`,
  its proof; `Rind/Lanes.lean`, both targets' vector lanes and bytes, and
  `Rind/RowSelect.lean`, what both targets' select proofs share.
- `Rind/Spec.lean` and `Rind/Bytes.lean`: the elliptic-curve, ChaCha20,
  Poly1305, and ChaCha20-Poly1305 specs and byte-conversion lemmas, and
  `Rind/ChaCha20Poly1305Test.lean`, the AEAD specs' known-answer tests; `Rind/Sha2.lean` and
  `Rind/Sha2Lemmas.lean`: SHA-512's, and `Rind/Sha2Test.lean`, its
  known-answer tests; `Rind/S2nSha512.lean`, s2n-bignum's SHA-512 spec,
  transliterated, and its proof that it is `Rind/Sha2.lean`'s;
  `Rind/Ed25519.lean`: Ed25519's;
  `Rind/HashSpec.lean`: SHA-1's, SHA-256's, MD5's, HMAC's, HKDF's, and PBKDF2's, and
  `Rind/HashSpecTest.lean`, their known-answer tests; `Rind/HpkeSpec.lean`: RFC
  9180's labeled key schedule, and `Rind/HpkeSpecTest.lean`, its known-answer
  tests; `Rind/Vale.lean`,
  `Rind/ValeBytes.lean`, and `Rind/Gf128.lean`: Vale's AES and GF(2^128) specs
  and their lemmas, and `Rind/AesInverse.lean`, FIPS 197's equivalent inverse
  cipher.
- `Rind/SpecTest/`: the spec tests' executable twins proven equal to their
  specs, the executable Ed25519 group operations in `Upstream.lean`, and
  `Server.lean`, the executable `admin/spec-tests` drives. See
  [the spec tests](#the-spec-tests).
- `Rind/X86_64/{Dispatch,QuicDispatch,DigestDispatch,DigestAlgorithm,AeadDispatch,HmacDispatch,GcmKey}.lean`:
  the hand models of the agreement, header-protection, digest, AEAD, and HMAC
  APIs' dispatch, `Rind/X86_64/SignatureBuffer.lean`, of the signature
  modules' `Buffer::write`, and of `aead::gcm::Key` over the AEAD model; `Rind/X86_64/HkdfExpand.lean` and
  `Rind/X86_64/Kdf/{TypesExternal,FunsExternal}.lean`, of what the HKDF and
  PBKDF2 pass leaves opaque, and `Rind/Aarch64/Kdf/VgExternal.lean`, of what
  aarch64's alone does; `Rind/<Arch>/MlKem/{TypesExternal,FunsExternal}.lean`,
  of what the ML-KEM pass leaves opaque, including portable's drop-time wipes,
  and `Rind/<Arch>/MlKem/AssemblyExternal.lean`, the assembly targets' opaque
  polynomial routines and their modelled wrappers.
- `Rind/Armv7/Curve25519.lean`: armv7's X25519 dispatch, with
  `ladder_neon_spec`, proven from the generated axiom for `armv7/x25519_neon.ml`'s theorem,
  over `Rind/Armv7/Dalek.lean`, the axioms restating BAIF's theorems, and
  `Rind/Dalek.lean`, BAIF's X25519 and byte encodings as those proofs read
  them; `Rind/Armv7/Ed25519.lean`, armv7's Ed25519, over the same axioms and
  `Rind/DalekEdwards.lean`, BAIF's Edwards points and encodings in
  `Rind/Ed25519.lean`'s terms, with `Rind/Armv7/Sha512Entry.lean`, armv7's
  `RunsSha512` and the axioms restating `armv7/sha512_armv4.ml`'s subroutine theorems, and `Rind/Armv7/Sha512Context.lean`, which `admin/prove`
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
  and PBKDF2 APIs'; `Rind/X86_64/Hpke.lean`, HPKE's key schedule;
  `Rind/X86_64/HkdfAead.lean`, HKDF's conversion to AES-GCM
  and ChaCha20-Poly1305 keys, and `Rind/X86_64/HkdfAes.lean`, to AES
  header-protection keys; `Rind/Aes.lean`, FIPS 197's AES on bytes and its
  key schedule word by word; `Rind/<Arch>/AesKey.lean`, each target's key
  expansion and block cipher on the AES instructions;
  `Rind/X86_64/AesCipher.lean`, `cipher::Aes` and AES header protection;
  `Rind/AesModes.lean`, `Rind/AesModesBytes.lean`, and `Rind/AesKw.lean`,
  SP 800-38A's CTR and CBC and SP 800-38F's key wrap on bytes, and
  `Rind/<Arch>/{AesModesLow,AesModesApi,AesKw}.lean`, their proofs;
  `hol-light/x86_64/aes_hw_spec.ml`, AES on the AES-NI instructions and CTR32's
  counter blocks, for the x86_64 routines' HOL Light proofs; and
  `Rind/GhashSpec.lean` and
  `Rind/X86_64/{Ghash,PartialBlock,AesGcmGlue,AesGcm,GhashClmul,AesGcmBy8,AesGcmClmul,AesGcmAead,AesGcmApi,AesGcmAny,GhashAvx512,AesGcmAvx512,AesGcmVaes}.lean`:
  the AES-GCM proof, on x86_64 alone; `Rind/Aarch64/{AesGcmModel,GhashPmull,AesGcmShort,AesGcm,AesGcmComposed,AesGcmLong,AesGcmAead,AesGcmAny}.lean`,
  aarch64's hand model and its PMULL GHASH and AES-GCM proofs;
  `Rind/S2nGcm.lean`, s2n-bignum's AES and GHASH specs, transliterated, and
  their proofs that they are Vale's; `Rind/S2nGcmAe.lean`, its GCM-AE,
  GCM-AD, and AES key schedules, likewise; `Rind/X86_64/GcmKey.lean`, the hand model
  of `aead::gcm::Key` and its proofs; `Rind/X86_64/AeadVec.lean`, the AEAD
  API's `Vec` buffers; `Rind/X86_64/ChaCha20Poly1305Api.lean`, the
  ChaCha20-Poly1305 and XChaCha20-Poly1305 proof down to the one pass, both
  shared with aarch64; `Rind/X86_64/ChaCha20Poly1305.lean`, the x86_64 one
  pass above aws-lc's and pyca/verified-garbage's routines, and
  `Rind/Aarch64/ChaCha20Poly1305.lean`, aarch64's; and
  `Rind/X86_64/VgChaCha20Poly1305.lean`, the x86_64 one pass over VG's IFMA
  routines;
  `Rind/VgChaCha20Poly1305.lean`, the proof that pyca/verified-garbage's
  ChaCha20-Poly1305 spec is `Rind/Spec.lean`'s, and
  `Rind/Aarch64/VgChaCha20Poly1305.lean`, the aarch64 one pass over its SVE2
  and NEON routines, and `Rind/Aarch64/VgChaCha20Poly1305Ct.lean`, the two axioms that
  state the leakage of the SVE2 ones over `verified-garbage/Cosim/Progs.lean`
  (`Cosim/PrintMain.lean`'s `vg-print` prints them for `admin/vg-bytes`), and
  `Rind/X86_64/VgMlKem768Ct.lean`, the ten that state ML-KEM-768's over
  `Cosim/ProgsX86_64.lean` (as `Rind/X86_64/VgP256Ct.lean` states IFMA
  P-256 ECDH's over `Cosim/ProgsX86_64P256.lean`); `Rind/VgChaCha20.lean`, the proof that
  pyca/verified-garbage's ChaCha20 spec is `Rind/Spec.lean`'s,
  `Rind/VgSha3.lean`, the proof that its SHAKE128 and SHAKE256, which its
  FIPS 204 spec hashes with, are `Rind/Sha3.lean`'s sponge,
  `Rind/VgChaCha20Glue.lean`, what both targets' `cipher::ChaCha20` proofs
  share, and `Rind/{X86_64,Aarch64}/VgChaCha20.lean`, each target's glue over
  VG's routines; `Rind/VgOutcome.lean` and `Rind/<Arch>/VgMlKem.lean`, the axioms
  restating what VG's ML-KEM-768 routines return; `Rind/VgMlKemSpec.lean`, the
  proof that VG's FIPS 203 spec is SymCrypt's at ML-KEM-768.
- `Rind/Rsa.lean` and `Rind/RsaLemmas.lean`: RFC 8017's signing and
  verification, transliterated, and its lemmas; `Rind/X86_64/{RsaBytes,RsaMont,RsaPublic,RsaKey,RsaVerify,RsaPss}.lean`:
  the RSA verification proof, on x86_64 alone,
  `Rind/X86_64/RsaDispatch.lean`, the hand model of the signature API's RSA
  public keys and key pairs and its theorems, `Rind/X86_64/{RsaGather,RsaExp,RsaPrivate}.lean`:
  the private operation's proof, and `Rind/X86_64/{RsaPrivKey,RsaLoad,RsaSign}.lean`:
  private key loading's and signing's.
- `Rind/Aarch64/RsaMont.lean`: the Montgomery product axiom and the
  wrapper proofs derived from it.
- `Rind/SymCrypt/{Defs,Sha3}.lean`: SymCrypt's Lean FIPS 202 spec, vendored;
  `Rind/Keccak.lean`: s2n-bignum's Keccak spec, transliterated, and its proof
  that it is SymCrypt's; `Rind/Sha3.lean`: the sponge over bytes, and its
  proof that it is SymCrypt's; `Rind/KeccakStates.lean`: Keccak-f states as
  lanes, shared by `Rind/<Arch>/KeccakDispatch.lean`: rind's Keccak-f dispatch
  on each target, and `Rind/Portable/Keccak.lean`: the portable backend's
  Keccak-f; `Rind/X86_64/Sha3.lean`: the SHA-3 and
  SHAKE proofs, which `admin/prove` writes for aarch64 and the portable backend.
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
  ML-KEM-1024's eight-way AVX-512 matrix sampling;
  `Rind/X86_64/MlKemKeygen.lean`: K-PKE key generation;
  `Rind/X86_64/MlKemKeygenRow.lean`: the lanes of x86_64's interleaved key
  generation;
  `Rind/X86_64/MlKemKem.lean`: its encapsulation, the encapsulation key
  check, and decapsulation of a key with its decoded form, as FIPS 203's;
  `Rind/X86_64/MlKemDecapKey.lean`: its decapsulation key parsing, as FIPS
  203's input checks, key generation, and decapsulation of any key, VG's
  routines included where they run; `Rind/X86_64/KemModel.lean`: the hand
  model of `high::kem` and the parameter sets' impls;
  `Rind/X86_64/MlKemApi.lean`: the KEM API for ML-KEM-512, ML-KEM-768, and
  ML-KEM-1024.
- `Rind/XWing.lean`: draft-connolly-cfrg-xwing-kem, transliterated;
  `Rind/X86_64/XWingModel.lean`: the hand model of X-Wing's keys and
  `impl Algorithm for XWing`; `Rind/X86_64/XWing.lean`, on both targets:
  X-Wing's construction and public KEM wrappers, given ML-KEM-768's
  contracts. `Rind/X86_64/XWingApi.lean` instantiates them on both targets.
  `Rind/Aarch64/XWingDispatch.lean` proves the SHA3 dispatch.
- `Rind/<Arch>/ShaBlocks.lean`: SHA-1 and SHA-256's block
  functions, SHA-1's padded last blocks, and SHA-256's padded last blocks and
  finish; `Rind/Aarch64/Sha256Hw.lean`, the wrapper theorem for aarch64's routine with
  the SHA-256 instructions, and `Rind/Aarch64/Sha256HwAsm.lean`, its Lean
  proof; `Rind/X86_64/Sha256Shaext.lean`, the theorems for
  x86_64's routines for the SHA extensions and the proof of the finish's
  padding; and `Rind/S2nSha256.lean`, s2n-bignum's SHA-256
  spec, transliterated, and its proof that it is `Rind/HashSpec.lean`'s;
  `Rind/HolSha1.lean`, the same of rind's HOL Light SHA-1 spec,
  `sha1_spec.ml`, which armv7's SHA-1 proofs state;
  `Rind/S2nChaCha20Poly1305.lean`, rind's HOL Light ChaCha20-Poly1305 spec,
  transliterated, and its proof that it is `Rind/Spec.lean`'s.
- `admin/prove` copies the other `Rind/X86_64/` models and proofs to
  `Rind/Aarch64/` with the target renamed, and the hash, KDF,
  header-protection, and SHA-3 and SHAKE ones to `Rind/Portable/`.
- `Rind/Portable/{TypesExternal,FunsExternal,Compare,Sha256Compress,Sha512Compress,Sha512Entry,ShaBlocks,CtEqual}.lean`:
  the portable backend's opaque items, its compares' hand model, and its own
  proofs, which [the portable backend](#the-portable-backend) describes.
- `parked/Rind/Portable/{Mont,RsaMont,Bignum}.lean`: the portable backend's
  RSA verification proofs, which no build reads until
  [their quest](/quest/m1/rsa-verify-portable-four-product.md)
  reproves them.
- `admin/prove` copies the portable backend's hash, HMAC, and
  header-protection files to `Rind/Mcu/` with the namespace renamed. It
  also shares x86_64's single-block ChaCha20 proof, AEAD dispatch (with
  AES keys excluded) and `Vec` model. The `ChaCha20*`, `HChaCha20` and
  `Poly1305*` files cover the ESP32-S3 AEADs.
  `Rind/Mcu/{TypesExternal,FunsExternal,Sha256IramModel,Sha256Iram,Sha512Rolled,Sha512Entry,ShaBlocks,HashAxioms,Axioms}.lean`:
  the microcontroller build's opaque items, the IRAM SHA-256's hand model,
  and its own proofs, which [32-bit microcontrollers](#32-bit-microcontrollers)
  describes, over `Rind/Sha2Rounds.lean`'s lemmas.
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
  `Rind/Ed25519Points.lean` and `Rind/Ed25519Limbs.lean`: extended and cached
  coordinates with curve25519-dalek's doubling and addition, and the limbs of
  its AVX2 backend's field elements; `Rind/X86_64/Ed25519Avx2Table.lean`: the
  AVX2 port's tables of `B`'s and `[2^128]B`'s odd multiples;
  `Rind/Ed25519Avx2Arith.lean`, `Rind/X86_64/Ed25519Avx2Vec.lean`,
  `Rind/X86_64/Ed25519Avx2Field.lean`, `Rind/X86_64/Ed25519Avx2Points.lean`,
  and `Rind/X86_64/Ed25519Avx2Lanes.lean`: the AVX2 port's intrinsics lane by
  lane, models of its field operations and their limbs, models of its point
  operations with their bounds and results, and the translated field and
  point operations, which compute their models; `Rind/X86_64/Ed25519Avx2Loop.lean`:
  its table reads, digit additions, odd-multiple tables, loop, and `msm`;
  `Rind/X86_64/Ed25519Avx2Words.lean`: `Fe4::new`'s and `Fe4::split`'s
  limbs and words; `Rind/X86_64/Ed25519Avx2Msm.lean`: the wrapper
  `edwards25519_msm`; `Rind/X86_64/Ed25519MsmDispatch.lean`: x86_64's
  dispatch between it and `Rind/X86_64/Ed25519Msm.lean`'s loop.
- `Rind/X86_64/Naf.lean`, on both targets: that `low::generic::naf::public_naf`
  writes a scalar's width-2, width-5, width-6, or width-8 non-adjacent form,
  for any number of words, which P-256's and P-384's ECDSA verification, the
  NIST curves' public sums, and Ed25519's multi-scalar multiplication read;
  `Rind/X86_64/Ed25519Msm.lean`: that multiplication, its static tables
  included, and `edwards25519_sum`, the shared-doubling sum of any number of
  public point products.
- `Rind/X86_64/Ed25519Sum.lean`, on both targets: that Edwards25519's and
  ristretto255's `public_mul_sum` return each point times its scalar, summed,
  in extended coordinates, over the terms of any iterator that yields them and
  then `None` without changing state (`Yields`), on x86_64 for scalars below
  2^255, as every `Scalar` is, through `sum_passes`'s passes of `public_msm`
  and `edwards25519_sum`.
- `Rind/X86_64/P256Sum.lean`, `Rind/X86_64/P384Sum.lean`, which `admin/prove`
  writes from it, and `Rind/X86_64/P521Msm.lean`, on both targets: that each
  NIST curve's `public_sum` returns each point times its scalar, summed, in
  Mathlib's group of the curve's points, and `public_mul_sum_spec` that
  `public_mul_sum` does so over the terms of any iterator meeting `Yields`,
  through `sum_passes`'s
  passes, each returning the sum in affine coordinates or `None` at infinity.
  P-521's file also proves its point operations over s2n-bignum's routines.
  `Rind/<Arch>/NistKeys.lean` proves that P-521's `JacobianPoint::as_affine`
  returns the reduced affine coordinates of a finite point and `(0, 0)` at
  infinity.
- `Rind/X86_64/P256Dispatch.lean`, `Rind/X86_64/P256Agree.lean`, and
  `Rind/X86_64/P256.lean`: the hand model of P-256's key generation, and the
  P-256 agreement and key generation proofs, on both targets.
- `Rind/VgNist.lean`: that pyca/verified-garbage's NIST curve specs are
  rind's for any curve that matches; `Rind/VgP256.lean` and
  `Rind/VgP384.lean`: that VG's P-256 and P-384 match, and
  `Rind/<Arch>/VgP256.lean` and `Rind/<Arch>/VgP384.lean`, one per target,
  the axioms restating VG's theorems about its P-256 and P-384 routines.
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
  P-384 with SHA-384.
- `Rind/X86_64/P521Ecdsa.lean` and `Rind/X86_64/P521Signature.lean`, on both
  targets, over `Rind/<Arch>/P521KeyCheck.lean`, one per target: the same for
  P-521 with SHA-512.
- `Rind/X86_64/KeyLoad.lean`, on both targets: P-256 and P-384 PKCS#8 and
  SEC 1 key loading for the agreement and signature APIs, over
  `Rind/Der/Keys.lean`'s decoders.
- `Rind/X86_64/EcdsaPublicKey.lean`, on both targets: the signature API's
  P-256, P-384, and P-521 `ecdsa::PublicKey::new` of every SEC 1 point form, over
  `sec1::hybrid` and each curve's `PublicKey::decompress`.

## Trust base

Beyond Lean's kernel:

- Charon and Aeneas's translation, and Aeneas's models of `core`, with
  the models in `Rind/Core.lean` and `Rind/CoreLittleEndian.lean`.
- That each hand model computes what the Rust it quotes does. They add no
  axiom.
- That each Xtensa `asm!` block in `low/portable/sha256_iram.rs`, two
  rotate instructions or a load and byte swap, computes what the Rust that
  stands in for it on other targets does, which `Rind/Mcu/` translates.
- For the theorems that rest on `bv_decide`, the bitsliced AES's among them,
  Lean's compiler and its LRAT checker: each call adds an axiom that the
  compiled checker accepted a SAT solver's certificate.
- That `Rind/HashSpec.lean` transliterates FIPS 180-4, RFC 1321, RFC 2104,
  RFC 5869, and RFC 8018.
- That `Rind/HpkeSpec.lean` transliterates RFC 9180 sections 4, 4.1, 5.1
  and 5.3 for base mode and secret export.
- **HOL Light X25519 definition equivalence.** For the little-endian
  numbers of the scalar and coordinate, HOL Light's
  [`rfcx25519(k,q)`](https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/x25519.ml#L608) and Lean's
  `rind.spec.rfcx25519 k q` give the same canonical coordinate.
  HOL Light clamps and masks its inputs before applying the
  [`purex25519` group definition](https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/x25519.ml#L570).
  Lean uses the executable RFC 7748 Montgomery ladder. The equivalence is
  the [composition rule's X25519 exception](/quest/m2/verified/README.md#composition-rule)
  and is trusted when importing the s2n-bignum X25519 and X25519-base routine
  contracts on x86_64 and aarch64 and `X25519_NEON_SUBROUTINE_CORRECT` on armv7.
  Lean proves `vgX25519_eq_rfcx25519` and `dalekX25519_eq_rfcx25519` for all
  numeric inputs, including zero denominators and non-canonical coordinates.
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
  and that `Rind/Keccak.lean` transliterates s2n-bignum's `keccak_spec.ml`,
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
  `Rind/Armv7/AesHw.lean` rind's `armv7/aesv8_spec.ml` and
  `armv7/aes_ctr32_spec.ml`, and s2n-bignum's `aese`, `aesmc`,
  `aes_shift_rows`, and `aes_mix_columns`, `Rind/Armv7/AesInverseTables.lean`
  s2n-bignum's `aesd`, `aesimc`, `aes_inv_shift_rows`, and the inverse
  `MixColumns` word, and `Rind/Armv7/AesNeon.lean` rind's
  `armv7/aes_cipher_spec.ml`, `common/fips197_192.ml`, and
  `armv7/bsaes_schedule.ml`.
- That `Rind/Sha2.lean` restates cryptol-specs' SHA-512, its
  `processBlock_Common` as FIPS 180-4's, `Rind/S2nSha256.lean` and
  `Rind/S2nSha512.lean` transliterate s2n-bignum's SHA-256 and SHA-512 specs,
  `Rind/HolSha1.lean` rind's HOL Light SHA-1 spec, `sha1_spec.ml`, and
  `Rind/S2nChaCha20Poly1305.lean` rind's HOL Light ChaCha20-Poly1305 spec.
- That `Rind/Rsa.lean` transliterates RFC 8017's RSASSA-PKCS1-v1_5 and
  RSASSA-PSS signing and verification and RSASP1 by the CRT.
- That `Rind/Spec.lean`'s ChaCha20, Poly1305, and ChaCha20-Poly1305
  transliterate RFC 8439 and RFC 9001, its HChaCha20 and XChaCha20-Poly1305
  draft-irtf-cfrg-xchacha-03, its ECDSA FIPS 186-5, and
  `Rind/Ed25519.lean` RFC 8032 and s2n-bignum's encoding and decoding of
  edwards25519 points, whose `ed25519_decode` picks by Hilbert's choice as
  Lean's `Classical.epsilon` does.
- That `Rind/Vale.lean` transliterates Vale's AES and GF(2^128) specs and
  `hkeys_reqs_pub`, with the round functions Vale's AES spec assumes read as
  FIPS 197's, the S-box and `MixColumns` irreducible; that
  `Rind/AesInverse.lean` transliterates FIPS 197's equivalent inverse cipher,
  its inverse S-box and `InvMixColumns` irreducible; and that `Rind/Aes.lean`'s header
  mask is RFC 9001's, `Rind/AesModes.lean`'s CTR and CBC SP 800-38A's with
  RFC 5652's PKCS#7 padding, and `Rind/AesKw.lean`'s KW and KWP SP 800-38F's.
- That `Rind/X86_64/Simd.lean`'s and `Rind/Aarch64/Neon.lean`'s intrinsics
  compute what their instructions do beyond the inputs they are tested on.
  `admin/simd-vectors.rs` runs each x86_64 instruction on the checking
  machine's CPU, on every immediate it reads, zero and all-ones lanes, and
  random inputs from a fixed seed, and Lean checks each model gives the
  same. `admin/neon-vectors.rs` does the same for the aarch64 ones; its
  output is committed as `Rind/Aarch64/NeonVectors.lean`, which Lean checks
  on any host, and the `prove` workflow reruns it on an aarch64 CPU and fails
  if the output changed. `admin/avx512-vectors.rs` does the same for the
  AVX-512, VAES, and VPCLMULQDQ ones, committed as
  `Rind/X86_64/Avx512Vectors.lean`; `admin/prove` reruns it only on a CPU
  with those features, and fails if the output changed. The eight-way ML-KEM
  sampler's come last, after a marker line, and also need VBMI and VBMI2;
  without those, `admin/prove` compares through the marker. The AES models
  run the S-box and `MixColumns` as FIPS 197 computes them, bodies Lean
  evaluates while proofs keep the two opaque. All are tested on hardware,
  none under an emulator; `admin/prove` fails on a `core.core_arch` model it
  does not test.
- For `Rind/X86_64/Generated/S2nBignum.lean` and its AArch64 counterpart,
  the [generator's rules](#generated-axioms). These trust that loading an
  upstream proof file with `prove` admitting each goal prints the statement
  upstream proves. For rind's own proofs, the real proof run checks the
  printed statements. Both rely on the TOML vocabulary, the conjuncts
  `DROPPED` lists, the Rust binding and the frame check. x86_64's also relies
  on the hand translations in `admin/hol-axioms`' `aes`, `sha` and `sampler`
  methods: `cbc_enc`, `cbc_dec`, `aes_hw_encrypt`, `aes_ctr32_block`,
  `sha256_hash_blocks`, `sha256_shaext_finish_blocks`, `sha512_hash_blocks`
  and the `REJ_SAMPLE` functions map to their Lean counterparts there, not in
  the vocabulary.
- For the axioms in `Rind/Armv7/Generated/HolLight.lean`, the AArch32
  binding and frame rules in `admin/hol-axioms-armv7`, over the statements
  `admin/prove hol-light armv7` checks it proved against the emitted code.
- For the Lean proofs of rind's assembly, VG's models, which
  `admin/prove vg` checks against the CPU, and rind's extension of them in
  `verified-garbage/RindIsa/`, its semantics and its encoder, which `admin/prove
  vg` checks the same way and `admin/prove lean` against the bytes rind's
  Linux build emits.
- For the wrapper axioms under `Generated/`, that the quoted Rust call runs
  the byte-checked program with the binding's ABI and argument and result
  layout. `Rind/AssemblyAxiom.lean` reads the checked theorem's entry and exit
  conditions and matches them against the binding before substituting the
  arguments and result for the typed memory observations. The binding
  assumes Rust's borrow and ABI give the required separation, stack, and
  regions at entry. `admin/prove lean` checks the Rust quotes and the
  calls' ABI and symbols against the callees' signatures.
  `admin/assembly-wrapper-bindings` resolves each Rust operand and supplies
  its ABI register and wrapper argument to the Lean generator. Only
  `bn_mulx4x_mont`'s statement takes `LinuxBuild`. For the other RSA routines
  and AArch64 SHA-256, `admin/apple-bytes` checks the Apple assembly against
  the GNU/Linux build. On other non-Apple AArch64 targets, the contract relies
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
- For armv7's X25519 and Ed25519, BAIF's Lean proofs of curve25519-dalek and
  their three axioms, the restatement of each theorem as an axiom in
  `Rind/Armv7/Dalek.lean` (composed in `Rind/Armv7/Ed25519.lean` for Ed25519),
  and the translation `admin/prove dalek` compares, which shows the release
  rind builds is the code BAIF's proofs are about; and for X25519's NEON
  ladder, the fork's AArch32 model in `aarch32/`, which `admin/prove cosim`
  checks against qemu-arm.
- The translation ignores drops, which here wipe keys and keyed state and
  restore CPU state, and computes nothing an output
  depends on.

### Generated axioms

`admin/hol-axioms` generates the axioms its TOML manifests list from
the statements of the HOL Light theorems they cite, so a restatement cannot
say more than its theorem. `admin/prove bytes` runs it, in the `hol-light`
dev shell, and fails if a committed file under `Rind/<Arch>/Generated/` with
its header differs from its output. The hand-written statement each replaces
stays a theorem, under its old name and `@[step]`, proven from the generated
axiom, so a hand-written statement stronger than its theorem fails to build,
as `admin/test-hol-axioms.lean` checks.

armv7's cited theorems are all rind's own, on the fork's AArch32 model, which
`Axiom`'s readers do not cover, so `admin/hol-axioms-armv7` translates them,
from the statements `admin/prove hol-light armv7` checks are the proven ones
in `proofs/hol-light/armv7/statements.json`. It matches each Rust wrapper,
exactly, to one of a few call shapes, its C call to the modeled AAPCS argument
registers, and its routine to the byte list the proof asserts its object
holds, which also gives the code's length. It checks memory against
the declared argument and callee stack regions and checks the register frame
against the AAPCS. When a wrapper narrows the return word, the theorem must
bound the word before the narrowing. The prefix comparison's axiom keeps
the theorem's premise that the length fits the 32-bit argument register,
since Lean's `usize` is 64 bits wide; `Rind/Armv7/CtEqual.lean` states it
as a hypothesis of `ct_compare_bytes_spec`, `ct_equal_word_spec`, and
`ct_equal_spec`, which each caller discharges from its tag's length of at most 16 bytes, or HMAC's
`verify` from its digest's of at most 64.

The x86_64 and AArch64 rules rely on the following.

- **Reading the statement.** HOL Light loads s2n-bignum's base and then each
  cited proof file, with the printing program's `prove` admitting each goal,
  so it parses and type-checks every statement as the real proof does,
  without the proof's run time, and prints each cited theorem's conclusion as
  JSON, fully parenthesized and typed, with the frame's ABI abbreviations
  rewritten to their definitions. Whether the statement is proven stays with
  upstream's published proof. Each object a proof file asserts its bytes
  against is assembled from the fork's source, so `define_assert_from_elf`
  checks the bytes as in s2n-bignum's own build. A cited file must be the one
  `admin/prove-bytes` checks the wrapper's block against, unchanged from
  upstream at the fork's base, as `admin/prove bytes` checks of the whole
  fork before it runs, comparing it with upstream's tree, or one the fork's
  `RIND.md` lists as changed, with its routine source or not. The axiom then
  cites the fork's file, whose proof `admin/prove hol-light` checks, since
  upstream's CI checks only upstream's. A `RIND.md` bullet that names no file
  in backticks on its first line fails the run, since that is all
  `fork_unchanged` reads of it. The definitions and
  decoder the statements load are the fork's: its `x86/proofs/x86.ml`,
  `decode.ml`, and `instruction.ml`, which `RIND.md` lists as changed only
  to add instructions, so the ABI frame lists the frame check expands and the
  decoding of each prologue and epilogue instruction are trusted as theirs. The statements are cached under a key that hashes
  the printing program with every file it loads, the fork, and the dev shell;
  the comparison runs on a cache hit too.
  For rind's own proofs, each HOL Light worker prints the cited statements
  after proving them. `admin/prove hol-light` compares successful workers'
  statements with the committed `proofs/hol-light/<arch>/statements.json`,
  which `admin/prove bytes` reads. Each cited unit's cache key includes that
  snapshot. To refresh it, run `admin/prove hol-light <arch>` for all cited
  units, then copy `.tmp/prove/hol-light/<arch>-statements.json` to the
  committed path. Only real proof runs write these statements.
  Separate print sessions isolate the Edwards base multiplication definitions
  that clash with the other x86_64 proofs, and the compression theorems
  from the mlkem-native revision pinned by `admin/import-mlkem-native`.
- **Dropped machine conjuncts.** `DROPPED` in `admin/hol-axioms` lists each
  with its reason: the entry and return address, the stack pointer, the
  return address's slot, `C_ARGUMENTS`, the routine's bytes and its constant
  table's (which `admin/prove bytes` checks in the Linux build and
  `admin/apple-bytes` in Apple's; the axiom takes `LinuxBuild` for a routine
  `admin/apple-bytes` lists as unchecked), and a table's RIP-relative reach,
  which the linker guarantees. For s2n-bignum a table drops only for a
  block with one `sym` operand whose bytes `admin/prove bytes` checks are
  the routine's `_constant`. For rind's own naked functions the generator
  reads the table layout from Rust and checks the relocation offsets in
  the object the HOL Light proof asserts.
- **`nonoverlapping`.** Each range resolves to an allocation, an offset, and
  a length; a range naming an argument must lie inside it, and the code's,
  a number or its own `LENGTH` (`_mc` in the main theorem, `_tmc` in the
  core), measured from wherever it starts, must end within the bytes the proof asserts
  or the wrapper's restores after the block, at least 2 bytes for each
  callee-saved register the block writes (upstream's
  `curve25519_x25519base_alt` theorems state 4 bytes more than the code).
  No range may
  reach 2^63 bytes from its allocation's base, so no two offsets name one
  address by wrapping around the 64-bit address space. A conjunct drops
  only between distinct allocations one of which is a `&mut` argument, the
  routine's code, or its stack, or the constant table against anything but a
  `&` argument, or between disjoint parts of one allocation. Two `&`
  arguments may alias. For aligned x86_64 word arrays a sufficient hypothesis
  is that the arrays have no word in common, since an overlap must include
  a whole word. Overlapping ranges of the same pointer require `False`,
  including parameters bound to the same Rust argument. Other unresolved
  overlaps fail generation.
  `nonoverlapping_modulo (2 EXP 64) (val p,n) (val q,m)`, which defines
  `nonoverlapping (p,n) (q,m)`, reads alike, with the code's address `pc`,
  a number there, standing for `word pc`. `p = q \/ nonoverlapping ...`, in
  the subroutine theorem or its core, drops where its second disjunct would.
- **AArch64 inline blocks.** `aligned_bytes_loaded` requires the bytes
  checked by the Linux and Apple builds and the instruction alignment
  AArch64 guarantees. The generator binds `PC` to the block entry and
  `C_ARGUMENTS` to the wrapper's operands in `X0` through `X7`. The direct
  theorem must end at the routine's return instruction, which the byte
  check matches to the block exit. For a block that calls local subroutines,
  this is the first return instruction. A subroutine theorem gets its arbitrary
  return address from `X30` and its stack from `SP`, aligned to 16 bytes by
  the Rust inline assembly contract and AAPCS64. Its core frame can
  exclude caller-saved registers if the instructions outside its range
  are matched stack saves and restores, and every core precondition holds
  at that entry. Those are pushes of callee-saved pairs and frame
  allocations, undone in reverse, then stores of callee-saved pairs into
  the allocated frame, loaded back in any order before it is freed. A core
  whose local subroutines push below its entry names that stack's base, a
  multiple of 16 bytes further down, which the block's stack then includes.
  The stack ranges the generator drops must fit in the space those
  instructions allocate. Any slice bounds needed by the core frame also
  become hypotheses.
- **Values and results.** `bignum_from_memory (p,k) s = v` binds `v` to the
  `k` words at its offset in the argument `p` names, which they must lie
  inside; in the postcondition, of the result for the `&mut` argument.
  `bignum_pair_from_memory`, `bignum_triple_from_memory`, and
  `bignum_quadruple_from_memory` read two, three, or four such numbers one
  after another, as a tuple; `wordlist_from_memory` reads words as a list,
  of `u8`, `i16`, `i32`, or `u64` as its words are 8, 16, 32, or 64 bits
  wide, and `read (memory :> bytes (p,k))` the number `k` bytes of a `u8`
  array encode, or of a wider array its words, least significant first. A read of a slice must be of all of it, its length the variable
  the block passes the slice's `len()` in, or another slice's: a read of
  `p` at `q`'s length reads all of `p` under the hypothesis
  `p.val.length = q.val.length`, and a range `(p,c * val k)`, `k` `q`'s
  length, lies inside `p` under `c * q.val.length ≤ p.val.length`, only in
  a checking wrapper's `<name>_unchecked` routine, below, whose wrapper
  asserts those lengths. Fixed reads also require the slice to have the
  stated length. Scratch space only needs to cover the range the frame
  writes. The RSA Montgomery wrapper `nohw` likewise takes explicit slice
  bounds. These hypotheses precede the theorem's own. Any other wrapper's
  block reads each slice at its own length. `C_RETURN s = w`, or `read RAX s = w`, which defines it, states the
  wrapper's result, which must return the block's `rax` output `ret`
  through one of `RESULTS`' expressions (`ret`, `ret as usize`, `ret == 0`,
  `ret > 0`): `w` is `word n`, `word (bitval b)`, or a `COND` of them, and
  the axiom states the result as that value, opening `Classical` for an
  `if` on a proposition. A `&mut` slice's result keeps its length, which no
  code can change. `read (memory :> bytesN p) s` reads one element of an
  argument's array, its integers `N` bits wide, at a constant offset or at
  `p` plus a constant and multiples of `N/8` times terms, such as `N/8 *
  (32 * j + i)`, every value of each of which a quantifier `!i. i < k ==>
  ...` keeps inside the array, or inside one row of an array of rows. A
  word, read or passed by value, is its `BitVec`. `!i. i < k ==> !j. j < l
  ==> read ... = f i j` binds `f` to the function reading those elements,
  anywhere it is used, applied or not: the theorem holds of every `f` its
  antecedent allows, and that function, whatever it reads past the bounds,
  is one. A row of an array of arrays reads as that row. A theorem
  variable bound in no role, such as `l` in `read (memory :> bytes (a,384))
  s = num_of_wordlist l ==> LENGTH l = 256 ==> ...`, stays a variable: the
  result quantifies it over the hypotheses and conjuncts that mention it,
  which then state nothing of a run for an `l` no run has. Every
  other antecedent and precondition conjunct becomes a hypothesis, and every
  other postcondition conjunct the result. AArch64 signed word results
  (`ival`) use `BitVec.toInt`, and a `u8` result equals the low byte of
  an existentially quantified return word. A quantifier inside one becomes
  Lean's, its variable renamed away from every other name the axiom uses,
  and a `let` its body with the bound term in place of its variable. The postcondition must set RIP to
  the return address and pop it, or leave RSP unstated for a block whose
  core theorem's frame keeps RSP and which runs nothing outside its range
  but the stripped `ret`, so returns with RSP where it found it.
- **Vocabulary.** `admin/hol-axioms.toml` maps each HOL Light constant, at its
  type, or term shape to Lean, each with why the two mean the same; a shape
  may take subterms, which it translates in turn, as
  `if p_256 divides n then 0 else inverse_mod p_256 n` takes `n`. A
  constant defined as a numeral, such as `p_256`, is checked equal in Lean,
  and `inverse_mod p_256 (2 EXP 256)` is checked to be the inverse of
  `2 ^ 256` below `p256`. A shape's `?n` holes match any term, the same
  one at each use, so a term whose meaning depends on its context, such as
  `ed25519_decode n` under `ed25519_validencode n`, translates only in that
  context. An unlisted constant or term shape fails the run.
- **Binding.** The generator reads the wrapper from the Rust: an
  `#[inline(never)]` function, `pub(crate)`, or for a routine whose slices'
  lengths are related the private `unsafe fn <name>_unchecked` its checking
  wrapper calls, whose body is one `asm!` block, and for a
  result, `let ret: u64;` before it and one of `RESULTS` after it, passing
  each `C_ARGUMENTS` position's argument by `as_ptr` or `as_mut_ptr` of an
  array or slice, or of the field `.0` of a struct around an array, a
  slice's `len()`, or a `u64` by value. An array holds
  `u8`, `i16`, `i32`, or `u64`, directly, in rows (an array of arrays, or of
  structs Rust does not pad), or in a `#[repr(C, align(a))]` struct around
  it, whose alignment drops an `aligned n p` antecedent where `n` divides
  it and `p`'s offset. Each argument goes in its System V register, every
  output operand's destination `_` but the result's `ret`.
  AArch64 uses the AAPCS64 registers and reads the output from the register
  assigned to the result. It recognizes conversions to `u8` or `usize`
  and comparisons of the word to zero. It also recognizes the compare
  wrappers' minimum length and the two little-endian limbs of a
  `u128::from_ne_bytes` operand.
  A variable bound in two roles (entry, stack pointer, return address,
  argument, table, or value) fails, as does a second read of RIP or RSP, and
  anything else.
  A checking wrapper, which `admin/parse-asm` emits around every routine
  whose Rust asserts its slices' lengths, holds only those assertions and
  the call; `admin/prove` `--include`s it, so Aeneas translates the
  assertions, and leaves `<name>_unchecked` opaque. Each generated axiom about
  such a routine is about `<name>_unchecked`, and the theorem about the
  wrapper, under its old name, is proven from it through the assertions;
  `bignum_modadd_short` on each target checks a too-short slice fails the
  translated wrapper, as `wrappers_refuse_mismatched_slices` checks it
  panics in Rust.
- **Frame.** Each memory range the frame lets change must be the `&mut`
  argument's or below the stack pointer, where `asm!` without `nostack` may
  write. Each register it lets change must be one the block declares as an
  output, or one the block is shown to keep: `RSP`, which the stripped
  `ret`'s pop would have moved back, flags unless the block says it preserves
  them, and any register neither the core theorem's frame nor the prologue
  and epilogues around its range write. HOL Light decodes those, and each
  must be a `push` of a register, a `pop` in an epilogue, `sub` or `add` of
  a constant to `rsp`, or the `ret` ending each epilogue, which the block
  strips or `admin/prove bytes` checks branches to the block's end, so the
  core starts with the arguments the block passed. A core theorem that
  exits at several offsets, `read RIP s = word (pc + n1) \/ ...`, has an
  epilogue at each, the code after a `ret` before the last one being its
  own. Local subroutines may follow the last `ret`, where `admin/prove
  bytes` checks the block branches past them instead of returning, for a
  block holding their `ret`s and a core theorem: none of those forms
  branches, so only a call inside the core range, whose frame covers what
  they write, reaches them. A core theorem may set RSP to
  `word_add sp (word k)`, placing `sp` `k` bytes lower. The core theorem's own
  antecedents must hold of every run, as above, its stack range lying inside
  the block's own, placed by the prologue's depth, whose `sub` and `add`
  immediates are signed, and its precondition may only bind its variables,
  each in one role (an array's elements under a bounding quantifier, as
  above, or a list of words whose `num_of_wordlist` is a read of bytes,
  which every number is, of any width), and name its arguments, stack pointer, entry, and bytes,
  reading RSP at most once and loading its `_tmc` exactly once. An
  antecedent `LENGTH l = n` of such a list holds of a list whose `n` words
  hold as many bits as the read, so of one in every run. Its entry and exits must be
  `word pc` or `word (pc + n)` of the code's address, `n` a number or the
  length of its `_tmc`, or of all of it but its final `ret`, at the offsets
  HOL Light split the prologue and epilogues at. A subroutine theorem's frame lets every vector register
  change. A bound-free safety theorem may also bind the initial events
  and existentially quantify a trace function used only in its postcondition.
  A core theorem with a value bound cannot supply the frame.
- **Decoded register effects.** Without such a core theorem, HOL Light
  prints the complete decoded x86_64 block. The generator checks every
  instruction boundary against the byte check, including the bodies of
  local routines after the main return. It rejects unknown effects and
  indirect or out-of-block branches. It counts partial writes at full
  register width, both destinations of a multiply or exchange, and implicit
  string and vector writes. Only registers absent from those writes may
  be removed from the subroutine theorem's ABI frame by this check.
- **x86_64 bindings.** The generator reads the register operands and
  results of inline assembly and the System V argument order of naked
  function calls, including CPU tokens in the Lean call. The two P-256
  mixed additions must yield identical contracts after substituting the
  repeated pointer. SHA-256 finalization reads both digest registers.
  Of these HOL Light routines, only SSSE3 ChaCha20 requires `LinuxBuild`.
  Its two tables must share a section, which Mach-O does not guarantee.
  System V calls start with an aligned stack and room for the callee's
  frame. Linux and macOS reserve page zero and the upper canonical half
  of the address space, so the SHA address bounds hold on both.

`admin/test-hol-axioms` checks the generator fails on a theorem citing the
wrong routine, a constant missing from the vocabulary, a core theorem assuming
`nonoverlapping` between two `&` inputs, a frame writing an input or a register the block does
not declare, one variable for two arguments or for the return address and
the result pointer, a core theorem whose precondition fixes its code's address or whose range is not where the
prologue and epilogues were split, an exit whose epilogue ends in no `ret`, a postcondition leaving RSP
unstated whose core theorem may move it, a list length whose words hold
fewer bits than the read binding the list, one variable for two slices' lengths, a
slice read for another's length, a postcondition dropping the wrapper's
result, code after the epilogue's `ret` without local subroutines, local
subroutines without frame evidence, a result through an expression outside
`RESULTS`, another register, or another type, and a hand-edited generated
file. It also checks that a subroutine's separation premise on shared word
arrays survives as a hypothesis and that a repeated pointer cannot silently
satisfy it on one P-256 dispatch target.

### The spec tests

`admin/spec-tests` tests the transliterations above against what they
transliterate. `admin/prove spec-tests` builds the specs into an executable,
`Rind/SpecTest/Server.lean`'s `spec-server`, and the driver runs each on its
algorithm's published vectors in `thirdparty/vectors/` (CAVP's, Wycheproof's,
CCTV's, aws-lc's, and the RFCs' own), and ML-DSA's and SLH-DSA's ACVP vectors in
`thirdparty/acvp/`, and on random inputs from a fixed seed
compared with rind's output, and fails on any disagreement. The seed
reproduces every random input but those rind draws itself, having no seeded
API for them (RSA and ML-KEM keys, ML-KEM and X-Wing encapsulations, ML-DSA signatures,
ECDSA nonces, RSA-PSS salts, XChaCha20-Poly1305 nonces, and SLH-DSA keys and
signatures), which the module
documentation of `admin/spec-tests/src/main.rs` lists. RFC 6979's nonce,
which rind computes only hedged with randomness of its own, is compared
instead with RustCrypto's `rfc6979` on every curve under SHA-256, SHA-384,
and SHA-512, so a P-521 candidate spans two or three HMAC outputs. By default
`admin/prove spec-tests` runs a sample: a vector file
of more than 400 cases runs every k-th, the specs too slow for that fewer (PBKDF2's 4096-iteration vectors, SymCrypt's
ML-KEM, and VG's ML-DSA, as `admin/spec-tests/src/cases.rs` says of each), and a budget of 8 random cases a test from seed 1. The
`prove` workflow's nightly `spec-tests` job samples nothing: it runs every
vector the filters in `cases.rs` admit, and a budget of 64 random cases a
test from the run's own seed, each of the driver's groups of sections on a
runner of its own (`SPEC_TESTS_GROUP`), all against one `spec-server` that
the workflow's `spec-server-build` job links with `admin/prove spec-server`
and hands each row as `SPEC_TESTS_SERVER`. Most filters keep a spec to the domain its
theorems pass it; one is a runtime limit, PBKDF2's vectors past 100,000
iterations (RFC 6070's 2^24), which would take hours. A case may send more than one request, ML-KEM's and ML-DSA's sampled runs
spend a quarter of the budget, SLH-DSA's specs, which hash 1,000 to 2,000 times a
second, run a handful of each set's ACVP vectors, and a few random cases
whatever the budget, as `slhdsa` in `cases.rs` lists, and the specs `NO_RANDOM` in
`admin/spec-tests/src/main.rs` lists run on no random inputs; the driver's
table prints what each ran.

The `core` section, in the `rest` group, tests the standard-library models
the translations call, `Rind/Core.lean`'s and `Rind/CoreLittleEndian.lean`'s,
against a Rust oracle in `admin/spec-tests/src/core_models.rs`, which the
release profile builds with `overflow-checks = true` so that a model's panic
must match Rust's, on fixed and random inputs; it needs no Charon toolchain.
`admin/spec-tests/check-core-models` reads the models from the `.olean` files
the build wrote, so no Lean syntax hides one. Its `coverage` check, which
`admin/prove spec-server` runs, fails unless the oracle registers every
executable model, and exempts by name those with no behaviour to compare
(`NON_EXECUTABLE`), such as type aliases and the `Clone` of
`NonZeroU32Inner`, an alias of `Std.U32`. `admin/prove lean`, which no
workflow runs until a self-hosted runner can, runs the other two. `imports`, before the build, keeps
`Rind.CoreLittleEndian` out of the Portable and MCU targets' imports.
`placement`, after it, keeps the native-endian models (`_ne_bytes`, `to_be`,
and the like) in `Rind.CoreLittleEndian` and every other standard-library
model in `Rind.Core`, refusing one in any other hand-written module but the
intrinsic models and the target-local `opaque`s `TARGET_LOCAL` lists. Neither
check reads names under `Aeneas.Std`, so `placement` does not classify such a
model: one in any hand-written module other than `Rind.Core` and
`Rind.CoreLittleEndian` is trusted, not checked, while one in those two still
needs an oracle registration to pass `coverage`.

A spec Lean cannot run fast enough, or at all, runs through an executable
twin in `Rind/SpecTest/`, proven equal to it on the inputs the proofs pass
it:

- `nist.inv`, `nist.add`, and `nist.pow`, which `Classical.choose` and a
  recursion once per unit of the scalar define, through `invC`, `addC`, and
  the double-and-add `powC` on points of the curve, and ECDSA's signing and
  verification over them (`Nist.lean`);
- `edDecode`, a choice, through `decodeC`, RFC 8032's square root, which
  `decodeC_spec` proves picks the point a valid encoding names and refuses
  every encoding that names none (`Ed25519.lean`);
- `rsavp1` and `rsasp1Crt`, which raise before they reduce, by
  square-and-multiply mod `n` and mod each prime, RSASSA-PKCS1-v1_5's and
  RSASSA-PSS's verifications, propositions with existential witnesses,
  decided, PSS's computing MGF1's mask once, and their signings over
  `rsasp1Crt`'s twin (`Rsa.lean`);
- Vale's `gf128MulLE`, a product of Mathlib polynomials, through
  `Rind/Gf128.lean`'s bitwise multiplication, and GHASH and AES-GCM over it
  (`Gcm.lean`);
- Vale's and FIPS 197's S-boxes, opaque to proofs, which run as tables that
  `sboxFast_eq` and `invSboxFast_eq` prove are the bodies they evaluate;
- SymCrypt's `K_PKE.KeyGen` and `K_PKE.Encrypt`, whose loops update `Â`, a
  function, which Lean's compiler eta-expands so that each read of an entry
  samples the matrix again, through twins that sample it once into a table,
  which `sampleMatrix_eq` proves is the loop's, and ML-KEM's key generation,
  encapsulation, and decapsulation over them (`MlKem.lean`);
- X-Wing's functions, compiled calling SymCrypt's ML-KEM and SHA-3 before
  the permutation's compiled twin, through twins over the ones above
  (`XWing.lean`);
- s2n-bignum's SHA-512 `hashBlocks`, whose transliterated message schedule
  recurses without sharing, through `hashBlocksC`, which reads FIPS 180-4's
  schedule list, which `schedule_getElem` proves holds the same words, and
  keeps s2n-bignum's rounds (`S2nSha512.lean`);
- SHA-256, SHA-384, and SHA-512 through compression on arrays of machine
  words. The spec server uses these twins for HMAC, HKDF, PBKDF2, and RSA
  signing and verification. The equalities hold for every message (`Sha2.lean`).

`rfcx25519` runs directly on the RFC 7748, Wycheproof, and ACVP
Curve25519 vectors and against rind on random scalars and coordinates.
The tests exercise both settings of bit 255 of every non-canonical
coordinate in the masked range, small-order inputs, and scalar clamping.
X-Wing's spec tests call the same ladder.

The Ed25519 tests use the executable group operations in
`Rind/SpecTest/Upstream.lean` to exercise hashing, clamping, and encodings.
Those group operations compute `edwards_add` and double-and-add scalar
multiplication, since `edPow`'s transliteration of HOL Light's `group_pow`
adds the point once per unit of the scalar.

Run through a spec proven equal to them rather than themselves:
`Rind/S2nSha256.lean`'s SHA-256 runs on short messages only, as HOL Light's
message schedule, transliterated, recurses without sharing, while FIPS
180-4's, which it is proven equal to, runs on every vector; `Rind/S2nMlKem.lean`'s specs, which its bridges prove are FIPS
203's NTT, NTT⁻¹, and products, with no executable whole; `Rind/S2nGcm.lean`'s
AES and GHASH and `Rind/S2nGcmAe.lean`'s GCM and key schedules, which their
bridges prove are Vale's; and VG's specs but its FIPS 204 one,
which `Rind/Vg*.lean` prove are `Rind/Spec.lean`'s. VG's FIPS 204 spec,
which no spec of rind's restates, runs itself. Not run: `hkeysReqsPub`
and the P-256 and P-384 representation predicates, preconditions on a
routine's state rather than functions of inputs that vectors exercise.
