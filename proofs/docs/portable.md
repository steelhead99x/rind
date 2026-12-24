## The portable backend

The separate `Portable.MlDsa` translation covers ML-DSA key generation, signing
and verification for all three parameter sets, as [ML-DSA](mldsa.md) describes.
The separate `Portable.SlhDsa` translation covers all twelve FIPS 205
parameter sets over this backend's SHA-256, SHA-512 and Keccak-f proofs.
SLH-DSA's coverage is limited to 64-bit portable builds. The MCU translation
includes neither. The separate `Portable.Aes` translation covers the
backend's AES keys, the block, CTR, CBC and key wrap APIs, GHASH and
`mid::aes_gcm`, and `Portable.Symmetric` above it the AEAD and QUIC
header-protection APIs.

`admin/prove` translates the portable backend too, under `--cfg
rind_portable`, the cfg CI's portable jobs build with, on x86_64, into
`Rind/Portable/`: the hash, HMAC, KDF, and header-protection paths, down to
the SHA-2 block functions, RSA verification, down to `low::generic`'s word
routines and Montgomery products, X25519 down to dalek, and X-Wing over ML-KEM and
the SHA-3 sponge down to the Keccak-f above. None of that Rust picks by CPU, and Aeneas's `usize` is either width, so the
theorems hold on every target the backend builds for, but RSA's on 32-bit
limbs, which most 32-bit targets run and the translation, on x86_64, leaves
out, and the rolled SHA-384/512 32-bit microcontrollers run instead, which
[the next section](mcu.md#32-bit-microcontrollers) proves. The
x86_64 proofs of SHA-256's padding, the SHA-512 family, HMAC's keyed states,
the digest, HMAC, HKDF, and PBKDF2 APIs, ChaCha20 header protection, the
SHA-3 sponge, ML-KEM, and RSA verification are written for it with the target
renamed, as for aarch64, over what differs. RSA's lose the sections marked as x86_64's
alone, its AVX-512 IFMA public operation and pyca/verified-garbage's
`R² mod n`, which this backend never runs, and gain the lines marked as the
portable backend's in their place:

- `Rind/Portable/Sha256Compress.lean` and `Rind/Portable/Sha512Compress.lean`:
  SHA-256's and SHA-512's block functions, `low::generic::sha256` and
  `low::generic::sha512`, aws-lc's C in Rust, compute FIPS 180-4's
  compression of each whole block in turn. Each round and schedule step is a
  function the unrolled passes call with the working variables renamed, so
  one lemma covers every round, and `Window` says which pass's word each slot
  of the sixteen-word schedule window holds.
- `Rind/Portable/Sha1Compress.lean`: SHA-1's block function,
  `low::generic::sha1`, computes FIPS 180-4's compression of each whole block
  in turn, through `Rind/HolSha1.lean`'s round-by-round fold. Each round is a
  function the four twenty-round loops call five times an iteration with the
  working variables renamed, and `Window` says which schedule word each slot
  of the sixteen-word window holds.
- `Rind/Portable/Sha512Entry.lean`: `RunsSha512`, which assumes only the
  entry checks, as no dispatch picks a routine, and states SHA-512's block
  function's theorem in the form the SHA-512 proof takes it.
- `Rind/Portable/ShaBlocks.lean`: `Sha256Blocks` and `Sha1Blocks`, the entry
  checks alone.
- `Rind/Portable/Compare.lean` and `Rind/Portable/CtEqual.lean`: the
  constant-time compares behind ML-KEM implicit rejection, `hmac::verify`,
  and `pbkdf2::Secret::verify`,
  Rust here, read through raw pointers and `black_box`, so modelled by hand
  and proven in Lean. On x86_64 and AArch64 the contracts come from Lean
  proofs of the emitted assembly.
- `Rind/Portable/Mont.lean`: `low::generic::mont`'s routines on 64-bit
  limbs, each against `Nat` arithmetic: CIOS's interleaved loop, the
  schoolbook passes and Karatsuba's split of products and squares, with
  their scratch bounds as recursive functions checked at 128 limbs, and
  `redc`'s reduction with its final conditional subtraction. Its carry
  lemmas are `Rind/RsaLemmas.lean`'s, stated for a limb of any width, which
  the 32-bit microcontrollers' copy shares.
- `Rind/Portable/RsaMont.lean`: `mont_mul` and `mont_sqr` return
  `MontResult` at every width to 128 words, so `mont_products` discharges
  the `MontProducts` hypothesis RSA's theorems take, as
  `Rind/Portable/Rsa.lean` does for PKCS#1 v1.5 and PSS SHA-256 verification
  with every key that loads.
- `Rind/Portable/Entry.lean` gives RSA, X25519, Ed25519, ML-KEM and X-Wing their entry checks (`Runs`).
- `Rind/Portable/MlKemLayout.lean` connects the portable translation of
  `low::generic::{mlkem, mlkem_poly}` to the shared construction. Its
  NTTs keep FIPS 203 order and its sampler runs four lanes at every rank.
  `Rind/Portable/MlKem.lean` proves both translated VG probes return no
  token even at rank three. This discharges `MlKemApi`'s CPU checks and
  the condition encapsulation key parsing still places on VG's dispatch,
  the only one its statements keep. Key generation,
  key parsing, encapsulation and decapsulation therefore need no assumption
  that `SampleNTT` terminates. Invalid encodings fail before sampling.
- `Rind/Portable/Bignum.lean`: `low::generic::bignum`'s comparison, bit
  length, and `-n⁻¹ mod 2^64` by Newton's iteration, proven in the shapes of
  x86_64's s2n-bignum axioms.

`Rind/Portable/HashAxioms.lean` and `Rind/Portable/Axioms.lean` check
each theorem's axioms. X25519 and Ed25519 use BAIF's `RustAx.subtle`
contract and X25519 agreement also uses `RustAx.zeroize`. X-Wing inherits
both [dalek contracts](curve25519-dalek.md#curve25519-daleks-proofs) through X25519. AES also
uses `bv_decide`'s certificates. The other portable proofs use only Lean's own axioms.

The [32-bit microcontroller proofs](mcu.md#32-bit-microcontrollers) cover the
ESP32-S3 AEADs separately. The remaining portable operations share
some code with other targets.

- `Rind/Portable/AesSchedule.lean` proves `low::portable::aes`'s keys, one
  block, CTR and CBC in both directions, over [the bitsliced AES's
  proofs](aes.md#aes-block-header-protection-ctr-cbc-and-key-wrap) on this
  backend's translation. `Rind/Portable/AesModesApi.lean` proves
  [the AES block, CTR and CBC APIs](aes.md#aes-block-header-protection-ctr-cbc-and-key-wrap)
  above them. `AesQuic`, `AesGcmApi` and `GcmKey` prove AES header
  protection and one-shot AES-GCM, `GcmSealer`
  [incremental AES-GCM](aes-gcm.md), and `AesKw` AES key wrap.
- P-256, P-384 and P-521 still need proofs for the 64-bit portable
  implementation. [The armv7 proofs](../Rind/Armv7/Nist/) cover the 32-bit
  limbs. For P-521, `low/generic/limb64.rs` uses the same point and
  scalar code in `p521.rs` with a different fiat-crypto field. P-256
  and P-384 also use different scalar arithmetic on 64-bit limbs.
- RSA: signing over the products used by verification.

[The re-audit](/quest/m2/verified/re-audit.md) plans whatever still lacks a
proof after those.
