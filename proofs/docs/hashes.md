# SHA-1, SHA-2, MD5, HMAC, HKDF and PBKDF2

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
a hypothesis, in each target's own `Rind/<Arch>/ShaBlocks.lean`. On x86_64
`Sha256Blocks` states only that rind's checks pass and the dispatch picks a
routine. `Sha1Blocks` also states that the SHA extensions', AVX2, AVX and SSSE3
routines compute FIPS 180-4's block function, and that the SHA extensions'
routine for the padded last blocks pads as FIPS 180-4 does, as no proof covers
those yet. The integer routine, which CPUs without SSSE3 run, is proven:
`Rind/X86_64/Sha1Bridge.lean` carries
[`Sha1Proof.lean`](assembly-x86_64.md)'s contract to `compress_nohw` through the
generated call description and `sysv_x86_64_call.sha1`. Rust allows no slice of
2^63 bytes, and the theorems over SHA-1's blocks take that bound.
`Rind/X86_64/Sha256Shaext.lean` derives `sha256_compress_blocks_shaext_spec`
and `finish_padded_spec` from the generated SHA-extension axioms and proves that
the finish's padding, `padded` and `ended`, gives FIPS 180-4's last blocks.
`Rind/X86_64/ShaBlocks.lean` derives `sha256_compress_blocks_avx2_spec`
from the generated axiom for OpenSSL's AVX2 routine.
On aarch64, `Sha1Blocks` and `Sha256Blocks` assume the CPU check returns and
rind's entry checks pass. `Rind/Aarch64/Sha1Sail.lean` proves SHA-1's dispatch
for either CPU check result from both routines' runs on Arm's Sail model,
through the [`aapcs64_call.sha1`](aarch64-sail.md#the-aarch64-sail-pilot) ABI rule.
`Rind/Aarch64/Sha256Hw.lean` proves SHA-256's
from the two generated wrapper axioms, which come from runs on the same model
(`Rind/Aarch64/Sha256Sail.lean`), and
`Rind/S2nSha256.lean` proves that s2n-bignum's word-level block function
(`s2n.block_eq`) and `HashSpec`'s byte-level one (`sha256.compress_eq_fips`)
both compute `fips256.compressBlock`. Their composition, `s2n.block_words`,
is the single-block step of `s2n.hashBlocks_eq`.
`Rind/<Arch>/HashAxioms.lean` checks the axioms each theorem rests on: those
for SHA-256 on x86_64 and aarch64 and for SHA-1 on aarch64. Armv7 reuses the SHA-1 and SHA-256 padding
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
  from `Rind/Aarch64/VgPbkdf2.lean`'s theorems. VG's branch also takes the
  iteration count to be positive, which its `NonZeroU32` holds and the
  translation forgets. `Rind/Aarch64/Kdf/VgExternal.lean` models the slice
  wipe by replacing each byte with zero. Only aarch64 translates `mid::pbkdf2_vg`; the other targets'
  second pass leaves it opaque, as no CPU of theirs runs it.

HKDF's `prk_expand_spec` proves that `Prk::expand` passes exactly the requested
HKDF-Expand bytes to the key constructor. Its concrete instances are in `Rind/X86_64/Hkdf.lean`,
`Rind/X86_64/HkdfAes.lean`, and `Rind/X86_64/HkdfAead.lean` on both targets:

- `expand_hmac_spec`, `expand_prk_spec`: the `hmac::Key` and `Prk` are keyed
  under the algorithm with the `tag_len` bytes of HKDF-Expand;
- `expand_chacha_header_spec`: ChaCha20 header protection holds the 32 bytes of
  HKDF-Expand, through `header_new_spec` over `chacha20_new`;
- `expand_aes_gcm_spec`: an AES-128-GCM, AES-192-GCM, or AES-256-GCM key holds AES-GCM for
  the `4 * nk` bytes of HKDF-Expand, under `RunsAesGcm`, through
  `aead_key_new_spec` over `aes_gcm_new`;
- `expand_chacha20_poly1305_spec`: a ChaCha20-Poly1305 key holds the
  32 bytes of HKDF-Expand, through `aead_key_new_chacha20_poly1305_spec` over
  `chacha20_poly1305_new`;
- `expand_aes_header_spec`: AES-128 or AES-256 header protection holds
  FIPS 197's round keys for the `4 * nk` bytes of HKDF-Expand, under
  `RunsAes`, through `aes_header_new_spec` over `aes_header_new`.

`Rind/X86_64/Kdf/FunsExternal.lean`'s `new` wrappers turn a model's refusal into the panic its `expect` makes, so
each key constructor panics exactly where its `expect` does.

`hmac::Key` and `Context` reach each hash through function pointers, which
`Rind/X86_64/HmacDispatch.lean` models. HKDF and PBKDF2 call that model, so
`admin/prove` translates `high::hkdf` and `high::pbkdf2` in a second pass,
into `Rind/<Arch>/Kdf/{Types,Funs}.lean`, with the first pass's items and the
HMAC model opaque below it; `Rind/X86_64/HkdfExpand.lean` models
`Prk::expand_into`, whose slice of borrowed slices Aeneas cannot translate.
The theorems over an HMAC algorithm assume `RunsHmac`: `Sha1Blocks` for SHA-1,
`Sha256Blocks` for SHA-256, and `RunsHmac512` for SHA-384 and SHA-512, so `Rind/<Arch>/Axioms.lean`
checks their axioms. `RunsHmac512` is `RunsSha512` and, on x86_64, `RunsHmacVg`,
which `Rind/X86_64/VgHmacAudit.lean` proves.
Nothing proves all of x86_64's `Sha1Blocks` yet, so `Rind/X86_64/Sha2Audit.lean`
restates the digest, HMAC and HKDF theorems for SHA-2 alone, as `sha2.<name>`,
assuming only the entry checks and that each CPU dispatch picks a path.
`benchmarks/verified.toml` gives HMAC-SHA384, HMAC-SHA512, HKDF-SHA384, and
HKDF-SHA512 the same mark on exactly the CPUs and operating systems where it gives
SHA-512 its own, which are where `RunsSha512` holds, as defined with SHA-512's
theorems below. Their theorems are the generic ones over every HMAC algorithm,
or on x86_64 every SHA-2 one, where SHA-384 and SHA-512 select `RunsHmac512`, so
`Rind/<Arch>/Axioms.lean`'s `#print axioms` lists the axioms of every hash's
routines at once, SHA-256's included, and the SHA-384 and SHA-512 cases use only
SHA-512's.
`hmac::verify` and `Secret::verify` compare through `low::generic::ct_equal`,
which `Rind/X86_64/CtEqual.lean` proves returns whether its inputs are equal,
using contracts generated from Lean proofs of the inline assembly on
x86_64 and AArch64.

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
the SHA-512 instructions, which `Rind/Aarch64/VgSha512Audit.lean` uses to prove the
theorem `vg_sha512_compress_sha512_spec`. For the HOL Light proof,
`Rind/S2nSha512.lean` proves s2n-bignum's spec `Rind/Sha2.lean`'s, and for
VG's, `Rind/VgPbkdf2.lean` proves VG's spec `Rind/Sha2.lean`'s. The
digest API reaches each hash through function pointers too, which
`Rind/X86_64/DigestDispatch.lean` models, and `Rind/X86_64/DigestAlgorithm.lean`
models the `Algorithm` statics that hold them, and `Digest`, whose
`&'static Algorithm` Aeneas cannot end a borrow of `Digest` across.
