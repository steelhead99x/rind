# AES-GCM

On x86_64, `Rind/X86_64/AesGcmAead.lean` and `Rind/X86_64/AesGcmApi.lean`
prove AES-128-GCM, AES-192-GCM and AES-256-GCM from the AEAD API's `Key`
down to the SSSE3 and SSE2 paths above. With AES-NI,
PCLMULQDQ, SSSE3 and SSE4.1, the proof covers HACL*'s Vale routines on
CPUs with AVX and MOVBE but no VAES, and rind's own SSE AES-CTR and GHASH
on CPUs without AVX and for what Vale's routines do not take. On VAES it
covers rind's copies of BoringSSL's update kernels, the short and by-8
paths, by-16 on AVX-512, Vale's routines for short opens without AVX-512,
and verified-garbage's on Zen 5 for the lengths the selector leaves them
(`Rind/X86_64/AesGcmVaes.lean`). `admin/prove` copies the API proofs
to armv7 without the `Vec<u8>` specialization.

- `aes_gcm_new`: a key that is not the algorithm's length is refused, and
  otherwise the key holds FIPS 197's round keys for its bytes, as Vale's
  `key_to_round_keys_LE` lays them out, and the GHASH key powers Vale's
  `hkeys_reqs_pub` requires of `E_K(0)`, or by-8's table of its first eight
  powers, the VAES kernel's table and by-8's, or the integer table for `E_K(0)`;
- `aes_gcm_seal`: AAD of 2^61 bytes or more, or a message past 2^36 - 32
  bytes, is refused with `WrongLength`, the message left as it is; for the
  lengths rind takes, the ciphertext in place and the tag are Vale's
  `gcm_encrypt_LE` of the key, nonce, message, and AAD;
- `aes_gcm_seal_append_tag`: the same, refusal included, for a seal that
  appends the tag to any buffer: the ciphertext lands in the view its `as_mut` gives, and the call
  returns what its `extend` makes of that, handed the tag, given only what
  `extend` does with any bytes that long; and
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
`Rind/X86_64/AesGcm.lean`), and the SSE paths the rest. `aes_gcm_encrypt_spec` and `aes_gcm_decrypt_spec` state
the refusal of AAD of 2^61 bytes or more and messages past 2^36 - 32 bytes
(`WrongLength`, the buffer and tag left as they were) for every tier; Vale's
lengths are under 2^32, so its own two theorems never meet it. `Rind/X86_64/AesGcmBy8.lean`
proves by-8, as `Rind/X86_64/AesGcmModel.lean` models it by hand, is Vale's `gctr_encrypt_LE` and `ghash_LE` without their bound:
its counter is the block's 64-bit halves swapped, which `PADDD` steps as
`inc32` does, its rounds FIPS 197's, and its GHASH the Horner rule on the
padded blocks, with the eight-block loop's sum of descending powers of the
key `Rind/X86_64/GhashClmul.lean` proves equal to it.
For up to four message blocks and eight blocks in all,
`Rind/X86_64/AesGcmClmul.lean` proves `short_spec` from the hand model:
the independent counters compute GCTR, the byte comparison removes unused
keystream from a partial ciphertext block, and a single `add_tail` hashes
the padded AAD, padded ciphertext and length block in order. The translated
`tagged_from` checks both bounds and uses the same table on either path.
The file proves `tagged` is `gcm_encrypt_LE` and
`gcm_decrypt_LE` for a 96-bit nonce: the counter block is
`compute_iv_BE`'s, the length block `gcm_hash`'s, and the tag GCTR on the
hash under it, which the SSE `open` compares through `ct_equal`, so the opens
rest on `Rind/X86_64/CtEqual.lean`'s contracts too. AES-192 keys run SSE on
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
entry guard passes and the CPU-feature checks pick the SSE2 fallback
(`AesSse2Checks`), Vale's tier (`RunsValeAesGcm`), the PCLMULQDQ tier
(`RunsClmulAesGcm`), or a VAES tier (`RunsVaesAesGcm`), which also holds that
the AVX-512 tier's Zen 5 test and lazy verified-garbage key, opaque functions,
succeed, and the opens that `ct_equal`'s entry guard passes.
`Rind/X86_64/AesGcmVaes.lean` proves `AesGcm::new` on a VAES tier makes the
kernel's table from the hash key, with the PCLMULQDQ powers and Vale's, and
states `encrypt`, `decrypt`, and `tagged_from` there from
`Rind/X86_64/VaesUpdate.lean`'s bulk contracts, so `AesGcmAny` covers every
tier too.
`Rind/X86_64/AeadDispatch.lean` models the AEAD API's function pointers
(`Algorithm`'s `expand` and `Expanded`'s `Ops`), and `seal_in_place_append_tag`,
which is generic over its buffer.

On aarch64, AES-GCM is proven from the AEAD API down for either result
of the crypto extension check, for the AAD below 2^61 bytes and the message lengths the
API takes (up to 2^36 - 32 bytes), with AES-128, AES-192, and AES-256 keys.
`tagged_from` and `tagged` below it are proven at every length below 2^61
bytes with the same keys. Its GHASH key setup and hashing are proven at every
length. Aeneas translates `GhashTable::new` and `Ghash::add` around two
assembly GHASHes, rind's on PMULL and aws-lc's on NEON, each of which
builds its table and hashes whole blocks. `Rind/Aarch64/GhashPmull.lean`
proves that `GhashTable::new` builds the PMULL table of H to H^8 and their
Karatsuba middle terms, s2n-bignum's `htable8` (`ghash_table_new_spec`), and
that `PmullTable::ghash` is SP 800-38D's GHASH (`ghash_spec`), both through
their AAPCS64 binding. `Rind/Aarch64/GhashDispatch.lean` proves that
`Ghash::add` with either table is the Horner rule on the padded blocks,
Vale's `ghash_LE` (`add_dispatch`). Aeneas translates `short`, which picks
one of six assembly routines by key size and direction. Each encrypts and
hashes a short message in one pass, proven in `AesGcmShortAsm.lean`
([assembly](assembly-aarch64.md)) and called under
`aapcs64_call.aesgcmshort`. `Rind/Aarch64/AesGcmShort.lean` proves that
`short` is Vale's `gctr_encrypt_LE` from the block after the counter block,
and its tag GCTR from the counter block on `gcm_hash` of the AAD and the
ciphertext (`short_spec`). `Rind/Aarch64/AesGcm.lean` proves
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
`Rind/Aarch64/S2nAesGcm.lean` derives from generated axioms over `Rind/S2nGcm.lean`'s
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
is the opaque `KernelBuffersLow` in the proofs, as an address is outside
Aeneas's Rust; a pointer tag that sets
bit 63, as Android's heap tags do, runs the four-way kernels, so the proofs
cover either branch. With an AES-192 key, `stitched` runs rind's copies of
aws-lc's eight-way kernels on cores with SHA3, whose tables have
`eight_way`, and `Rind/Aarch64/AesGcm192.lean` applies `aapcs64_call.aesgcm` to
their runs on Arm's Sail model, which `Rind/Aarch64/AesGcm8x192Sail.lean`
lifts from `Rind/Aarch64/AesGcm8x192Kernel.lean`'s `kernel_ok`, obtaining the
wrapper contracts in the same vocabulary, AES-192 stated as s2n-bignum states the others
(`aes192Cipher_eq`). AES-192 past the short path on cores without SHA3 runs
pyca/verified-garbage's (VG's)
`vg_aes_gcm_{seal_contiguous,open}_prepared_aes` behind `seal` and `open`, whose
contracts `Rind/Aarch64/VgAesGcm.lean` uses through three generated bindings over VG's
own spec (`seal_spec`, `open_spec` in `Rind/Aarch64/AesGcmAead.lean` compose
them with `tagged`'s short path for the messages `vg` leaves to it).
`Rind/VgGcm.lean` proves VG's `Spec.Gcm.encryptWith` and `decryptWith` with
any AES key, a 96-bit IV, and a 16-byte tag are Vale's `gcm_encrypt_LE` and
`gcm_decrypt_LE`: FIPS 197's cipher and key schedule as each states them
(`Rind/VgAes.lean`, which x86_64's AES-CTR and AES-CBC proofs share), SP 800-38D's bit-by-bit product (Algorithm 1) as Vale's polynomial one, and
the counter, length, and padding blocks. `VgKey::new`, which Aeneas cannot
translate, is modelled by hand (`VgCtxOf`, quoting the Rust), and that its
context is VG's `KeyRepr` is proven from the FIPS 197 round keys `HwKeyIs`
holds. The cache model proves that `LazyVgKey::get` returns `VgKey::new`'s
context for the key it is asked about, on a cell that is empty or already
holds that key's context (`VgCellFor`). VG prepares the context in place,
appending eight powers of H and their count. Seal reads and writes the same
message buffer, passing its address for both source and destination.
The quote-checked `LazyVgKey` model in `Rind/Aarch64/Aes/TypesExternal.lean`
keeps the opaque CPU token and represents a null context by `none`.
`Aes/FunsExternal.lean` constructs that empty cell, so `GcmReady`
holds at setup with only the entry and CPU checks in `RunsAesGcm`.
`aes_gcm_clone_spec` still assumes that cloning preserves the invariant
(`VgCellClones`). The model cannot observe `get` filling the cell through
a shared reference.
`Rind/Aarch64/VgAesGcmCt.lean` proves Rind's constant-time contracts for the
three routines, which no theorem about rind's wrappers uses yet;
`admin/ctgrind`'s suppression for VG's open hides every secret-dependent branch report inside it, and
`ct_binsec_aes_gcm_prepared` checks the wrapper using the three contracts.
Without the crypto extension all three key sizes
run `composed` at every length, alternating CTR and GHASH over 128-byte
chunks and a final remainder. `Rind/Aarch64/AesGcmComposed.lean` proves it
GCTR and GHASH (`composed_spec`) from `AesModesLow.lean`'s CTR proof and
`GhashDispatch.lean`'s `add_dispatch`, which covers empty input, whole
blocks and zero-padded tails. `PairFor` ties the table and cipher to the
same CPU check and key. `cipher_dispatch` combines both paths. `Rind/Aarch64/AesGcmAead.lean` and
`Rind/Aarch64/AesGcmAny.lean` state `AesGcm`'s key setup, `encrypt`,
`decrypt`, `encrypt_any`, and `decrypt_any`, with refusals included. Both targets
use the same `AesGcmApi` proof above these results. On aarch64,
`RunsAesGcm` says the entry guard
passes and the crypto extension check returns. Only the hardware path
needs the SHA3 check to return and the lazy VG cell to start empty.

`aes_gcm_sealer` in `Rind/X86_64/GcmSealer.lean` and its aarch64, armv7,
portable and MCU copies proves `aead::Key::new` and
`aead::Sealer::{new, update, finish}` against Vale's one-shot `gcmEncrypt` for
AES-128, AES-192 and AES-256 under each target's `RunsAesGcm` hypotheses. The
underlying `sealer_of_key` also accepts any expanded key that is `SealerReady`,
one with the matching schedule and GHASH table. The proof covers
every partition, including empty pieces and splits inside a block. Wrong key
lengths and AAD of 2^61 bytes or more are refused. A piece that would take
the message past 2^36 - 32 bytes leaves the sealer and buffer unchanged,
and the proof continues through subsequent calls. Only individual slices
must fit in `usize`, so on a 32-bit target the message can still be longer
than any slice. armv7 also takes AAD under 2^32 bytes, as its
[one-shot theorems](aes.md) do.

`AeadDispatch` models the public dispatch and `GcmSealer`'s key borrow,
quoting the Rust. Aeneas translates the rest: `GcmSealer`'s `State` and
its `new`, `update` and `finish`, which take the key as an argument.
`GcmStreamProof` tracks the counter, GHASH after padded AAD and complete
ciphertext blocks, and the pending ciphertext prefix and unused keystream.
It proves final padding, big-endian bit lengths and masking at counter one.
`Rind/X86_64/GcmState.lean` and its copies prove the translated steps
keep this invariant for any key whose CTR and GHASH meet `Correct`, whose `cap`
bounds the input the target's GHASH takes.
`GcmMethods` and each target's `GcmBackend` prove the translated
`AesGcm::ctr` and `AesGcm::ghash` meet it from any accumulator. The constructor establishes both
the GHASH table and the AES schedule, including the round count x86_64's and
aarch64's CTR reads. These paths use separate CTR and GHASH proofs on every tier,
including VAES CTR on x86_64 and vpaes with NEON GHASH on aarch64.
`Rind/Armv7/GcmBackend.lean`, which `admin/prove` copies for the portable
backend and the MCUs, takes both from the one-shot proof's `PartsFor`, so it
covers armv7's crypto extension, NEON and bitsliced tiers alike.

`aead::gcm::Key`, which takes an IV of any length and tags of any
`TagLength`, is proven on the same tiers, in `Rind/X86_64/GcmKey.lean`, a
hand model over `AeadDispatch` that quotes `rind/src/aead/gcm.rs`, and on
aarch64 in the copy `admin/prove` makes of it. Its `new`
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
the cache model proves what it returns only on a cell `VgCellFor` its key,
empty or holding that key's context (`Rind/X86_64/VgAesGcmModel.lean`, which
quotes the Rust); `VaesReady` carries that invariant from `AesGcm::new`,
taking that `LazyVgKey::with` makes an empty cell (`RunsVaesAesGcm`). The
context `VgKey::new` makes satisfies VG's key contract (`vg_get_key_rounds`),
and VG's AES and GCM specs agree with Vale's (`Rind/VgGcm.lean`'s
`vg.gcm_aes_eq`, `vg.encryptWith_eq`, `vg.decryptWith_eq`).
`Rind/X86_64/VaesCipher.lean` proves the Rust wrapper's continuation from
whole blocks into the AVX2 partial block, and from the empty input case.
`Rind/X86_64/VaesApi.lean`'s separate-tag seal and open theorems on AVX2 and AVX-512 take the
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
from each (`avx2_bulk`, `avx512_bulk`). `Rind/X86_64/VaesApi.lean` uses these
to prove both tiers' seal and open with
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
