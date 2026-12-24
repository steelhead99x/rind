## 32-bit microcontrollers

On 32-bit microcontrollers, ESP-IDF or no OS, the portable backend runs
SHA-384/512 as a rolled loop for their small instruction caches,
`low::generic::sha512_rolled`. `admin/prove` translates it into `Rind/Mcu/`
from a second portable build, for `armv7a-none-eabi`, a 32-bit no-OS target,
so the cfgs pick the rolled SHA-512 as they do on every such target. Charon
cannot build an Xtensa target without Espressif's toolchain, so that build
also forces `rind_poly1305_32` and `rind_poly1305_split` to translate the
ESP32-S3 path. Xtensa splits each Poly1305 column into two 32-bit sums and
loads aligned blocks as words. Other targets use 64-bit sums when they force
`rind_poly1305_32`. The shared portable proofs run on this translation with
their namespace renamed, SHA-256's block function among them.

- `Rind/Mcu/AesSchedule.lean` is [the portable backend's proof](portable.md#the-portable-backend)
  of its AES keys, one block, CTR and CBC, over the bitsliced AES in one
  lane, and `Rind/Mcu/AesModesApi.lean` proves the block, CTR and CBC APIs
  above them. `Rind/Mcu/AesQuic.lean` proves AES header protection, and
  `Rind/Mcu/{AesGcmApi,GcmKey}.lean` one-shot AES-GCM over the 32-bit
  Karatsuba GHASH, as [AES](aes.md) describes. `Rind/Mcu/GcmSealer.lean` proves
  [incremental AES-GCM](aes-gcm.md), and `Rind/Mcu/AesKw.lean` key wrap.
- `Rind/Mcu/ChaCha20Cipher.lean` proves the portable cipher for any slice
  length, including the counter update after a partial block. It uses the
  same single-block loop proof as scalar x86_64.
- `Rind/Mcu/HChaCha20.lean` proves the ten rolled double rounds, output
  words and XChaCha20 subkey and nonce.
- Aeneas translates the aligned word load's check. `Rind/Mcu/WordCast.lean`
  models the borrow's address as unknown and the raw pointer cast as
  little-endian loads. Aeneas identifies slices by value. The block proof
  handles both results of the alignment check independently for each call,
  so it also applies when identical inputs have different addresses.
  `admin/prove` checks the two helpers' Rust excerpt against the source,
  and the spec tests run the cast's model against a Rust re-implementation
  of the little-endian load.
  `Rind/Mcu/FunsExternal.lean` takes `Rind/Hide.lean`'s model of the empty
  assembly barrier, the identity.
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
  wherever the loop is.
- `Rind/Mcu/Sha256Compress.lean`: the portable backend's proof of
  `low::generic::sha256`, which `admin/prove` copies with the namespace
  renamed, on the 32-bit translation.
- `Rind/Mcu/ShaBlocks.lean` and `Rind/Mcu/Sha512Entry.lean`: the portable
  files of those names over these theorems.
- RSA verification and public key loading on 32-bit limbs, which wasm32
  without wide arithmetic runs too. The same build translates
  `low::generic::limb32`, its Montgomery products over 32-bit limbs, and
  `limbs` and `join`, which split `PosInt`'s 64-bit words into them and
  back. `admin/prove` writes `Rind/Mcu/Mont.lean` from
  `Rind/Portable/Mont.lean` with `admin/limb32-proof`, which renames the
  widths and takes the lines its markers give, and copies the shared RSA
  proofs as it does for the portable backend. `Rind/Mcu/Limbs.lean` holds
  the 32-bit limbs' lemmas and `mont::sub_borrow`'s top-bit borrow, and
  `Rind/Mcu/RsaMont.lean` `limbs`, `join` and `mont_products`, which
  `Rind/Mcu/Rsa.lean` composes into SHA-256 verification. The build
  sets no `rind_lazy_der`, so `PublicKey::from_key` encodes the key's
  PKCS#1 DER at once; the shared `RsaDer.lean` proof establishes that eager
  encoding fits and succeeds for every loaded key. `Rind/Mcu/RsaPanicFree.lean`
  states their panic freedom. The SHA-256 these proofs run is this build's, so they do
  not reach wasm32's.

`Rind/Sha2Rounds.lean` holds the round, schedule, and compression lemmas
these proofs share with the portable backend's. `Rind/Mcu/HashAxioms.lean`
and `Rind/Mcu/Axioms.lean` check each theorem's axioms. The hashes,
ChaCha20 and RSA verification use Lean's own. The RSA loading and DER
verification theorems each have a compiled witness, including the eager
PKCS#1 encoder, so their axioms and entry facts are pinned. Ed25519 also uses
BAIF's `RustAx.subtle`.
AES, Poly1305 and the AEADs also use `bv_decide`'s
compiled LRAT checker. Only the ESP32-S3 selects this Poly1305 in a
shipping 32-bit build. The other targets' test-only 64-bit sums and
16-bit multiplies are outside this translation. The portable benchmark
tier covers other Poly1305 implementations, so it cannot carry this proof.
