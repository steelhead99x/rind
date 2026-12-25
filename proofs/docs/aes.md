# AES: block, header protection, CTR, CBC and key wrap

On armv7, with the crypto extension, with NEON alone, and with neither,
`Rind/Armv7/AesModes.lean` proves `mid::aes::Aes` key expansion
and block encryption against FIPS 197, and AES QUIC header protection
against the first five bytes of the encrypted sample. It proves that
`low::arm::aes_ctr::apply` increments the low 32 bits in big-endian order,
including wrap and a partial final block, over either assembly tier's counter
mode (`ctr_blocks_spec` takes it as `Ctr32Is`, NEON's from
`Rind/Armv7/AesGcm.lean`'s `neon_ctr32_vale`) and over `low::portable::aes_ctr`
(`portable_ctr_apply_spec`, below), and that `low::arm::aes_cbc` encrypts whole
blocks in place using SP 800-38A's chaining, NEON's through
`NeonKey::cbc_encrypt`'s translated loop over `vpaes_encrypt`
(`neon_cbc_encrypt_vale`).
On decryption, `expand_dec_key_spec` connects the key copy in `mid::aes` to
the backend constructor. The crypto extension's proof uses `AesHwDecKey::new`.
On NEON, `neon_cbc_decrypt_vale` proves the translated split and tail loop.
Each nonempty bitsliced prefix has at least eight blocks and its length modulo eight
is 0, 6, or 7. The routine writes its last input block back to the IV, which
chains the first single-block decryption. The empty prefix preserves the IV.
`neon_dec_key_new_vale` relates both stored schedules to Vale's equivalent
inverse schedule. The block and bulk proofs use the corresponding
restatements of the HOL Light theorems in `Rind/Armv7/AesNeon.lean`.
With neither, both directions run the bitsliced schedule described below.
Both mode key constructors assume only `CpuChecked`, that the CPU checks
return. `aes_new` assumes `RunsAes`, which also requires the entry guard to
pass.
`Rind/Armv7/AesModesApi.lean`, which `admin/prove` writes from x86_64's, proves
`cipher::AesCtr`, `AesCbcEncryptingKey`, and `AesCbcDecryptingKey`, PKCS#7
padding included, over these theorems on every tier; the theorems are
those listed for aarch64 below, except in the lengths they take. The assembly
reads its input's length in 32 bits, so CTR and both CBC directions assume a
buffer under 2^32 bytes, as every slice on a 32-bit target is but Lean's `usize`
does not say. `aes_cbc_encrypt_vec_spec` takes a padded `Vec` of at most 2^30
bytes: growth can ask for twice the old capacity, which must stay within
armv7's `isize::MAX`. `Rind/Armv7/AesCtr128.lean` restates CTR with a
128-bit counter through `aesCtr128`, which `Rind/HaclAesEq.lean` proves is
HACL*'s `Spec.Agile.CTR`, for AES-128 and AES-256 and under 2^32 bytes.

The bitsliced AES armv7 runs with neither NEON nor the crypto extension is
the portable backend's, `low/generic/aes_nohw.rs`, the same Rust x86_64 runs
without SSSE3. `admin/prove` copies x86_64's proofs of it, described below, to
`Rind/{Portable,Armv7,Mcu}/AesNohw*.lean`, so Lean checks them over each
target's own translation: four lanes in the x86_64 portable build and one in
the 32-bit Arm ones, which only the `batch` notation in `AesNohwCipher.lean`
tells apart. Aeneas's `usize` is either width and nothing else in this Rust
depends on the target, so the four-lane theorems hold wherever 128-bit
vectors are always there and the one-lane ones everywhere else. `Rind/Portable/AesSchedule.lean`, copied to
the other two, proves the key types that hold the bitsliced round keys:
`AesKey::new` and `AesDecKey::new` (`aes_key_new_spec`,
`aes_dec_key_new_spec`), one block in each direction, `AesKey::ctr32` down to
a partial final block (`aes_key_ctr32_spec`), `low::portable::aes_ctr::apply`
over it from a nonce and counter (`portable_ctr_apply_spec`, through
`Rind/AesCtr32.lean`'s proof that GCTR is SP 800-38A's CTR with a 32-bit
counter), and CBC in each direction.
`sbox` and `mixColumns` are irreducible definitions rather than opaque ones,
so the round proofs alone unfold them, through `sbox_eq` and `mixColumns_eq`,
and `Rind/AesSbox.lean` has the kernel check the S-box table against a
decision tree on its input's bits.

The portable backend's `cipher::{Aes,AesCtr,AesCbcEncryptingKey,AesCbcDecryptingKey}`
are proven over those key types, on its 64-bit and 32-bit translations alike.
`Rind/Portable/AesKey.lean` proves `mid::aes`'s key expansion and
`Rind/Portable/AesModesLow.lean` its CTR and CBC. `admin/prove` copies
x86_64's `AesCipher.lean` and `AesModesApi.lean` above them, whose theorems the
rest of this section lists, and both of these for the MCUs. They assume only
that the entry guards pass: this backend checks no CPU feature. The MCU's
`aes_cbc_encrypt_vec_spec` takes a padded `Vec` of at most 2^30 bytes, as
armv7's does. AES QUIC header protection follows from the same key and block
theorems through the copied `AesQuic.lean`, and AES key wrap through the
copied `AesKw.lean`, over `AesSchedule.lean`'s inverse cipher.
`KwWitnesses.lean` applies each key wrap theorem to a concrete key.

One-shot AES-GCM is proven on both translations, through `aead::Key` and
`aead::gcm::Key`: sealing with the tag apart or appended, opening in both
forms, IVs of 1 to 2^61 - 1 bytes, all seven tag lengths, and authentication
failures on open, which wipe the ciphertext (short inputs and wrong-length
tags leave the buffer unchanged). `admin/prove` writes each target's `AesGcm.lean` from armv7's,
described next, leaving out the lines between its `armv7` markers and taking
its `portable` ones. What remains is the `Portable` tier over that target's
own GHASH: the 64-bit word product of `GhashWide.lean` and `GhashNohw.lean`
from x86_64, or the 32-bit Karatsuba one of `Rind/Armv7/GhashNohw.lean`, each
under the shared `GhashFold.lean`. `AeadDispatch`, `AesGcmApi`, `GcmKey`
and the incremental `GcmSealer` are x86_64's above it. Nothing here calls assembly, so the lengths need no
2^32 bound and [the spec tests](hand-models.md#run-against-the-compiled-rust) run the
dispatch models. `Rind/Portable/GcmPanicFree.lean` adds that opening never
panics, and `Rind/Portable/GcmWitnesses.lean` applies each theorem to a
concrete key. The MCU's `aes_gcm_seal_append_tag_vec` bounds the sealed `Vec`
by 2^30 bytes, as CBC's does.

AES-GCM on armv7's bitsliced tier, `mid/portable/aes_gcm.rs`'s `Portable`, is proven from
the key to the API, over `Rind/Armv7/AesSchedule.lean`'s key setup, block, and
counter mode. `Rind/Armv7/GhashNohw.lean` proves the 32-bit
Karatsuba multiply. The shared `Rind/X86_64/GhashFold.lean`, copied into
`Rind/Armv7/`, proves the reduction and GHASH fold against
`Rind/Gf128.lean`. `Rind/Armv7/GhashNeon.lean` proves the same GHASH
contract for NEON's `NeonTable`, and `Rind/Armv7/GhashV8.lean` for the crypto
extension's `GhashTable`, from the axioms `Rind/Armv7/Generated/Aes.lean`
generates from the HOL Light proofs of their routines, and
`Rind/Armv7/AesHw.lean` restates the crypto extension's AES proofs. `Rind/Armv7/AesGcm.lean` proves `Parts::tagged`, which
encrypt and decrypt share, for any `Parts` whose table hashes, whose
`encrypt_block` is AES, and whose `ctr` is GCTR (`PartsFor`, `tagged_spec`),
`portable_partsFor` that `Portable` is one, and `arm_partsFor` that any
`Arm` is whose block key encrypts and counts as AES and whose table hashes,
`hw_partsFor` that the crypto extension's is, over `Rind/Armv7/AesHw.lean`'s
restatements of its AES proofs and `Rind/Armv7/GhashV8.lean`'s GHASH, and
`neon_partsFor` that NEON's is, over `Rind/Armv7/AesNeon.lean`'s of the vpaes
and bsaes proofs and `Rind/Armv7/GhashNeon.lean`'s of NEON GHASH's. Under `RunsAesGcm`, that the entry guard passes and the CPU checks
return, `aes_gcm_new_spec` keys the crypto extension's `Arm`, NEON's, or
`Portable`, whichever they pick, with the key's words. On any
`GcmReady` key, one whose tier's `Parts` are `PartsFor`,
`aes_gcm_encrypt_spec`, `aes_gcm_decrypt_spec`, `aes_gcm_encrypt_any_spec`,
and `aes_gcm_decrypt_any_spec` state `AesGcm`'s API against Vale's
`gcm_encrypt_LE` and `gcm_decrypt_LE` under x86_64's names, refusing the
lengths x86_64's refuse with `WrongLength`, so
`Rind/Armv7/{AesGcmApi,GcmKey,GcmSealer}.lean`, which
`admin/prove` writes from x86_64's, prove the AEAD API's `Key`,
`aead::gcm::Key` and `Sealer` above them, over `Rind/Armv7/AeadDispatch.lean`, x86_64's
model. The GHASH routines take their input's length in 32 bits, so armv7's
theorems take AAD, and an IV that is not 12 bytes, under 2^32 bytes, as
every slice on a 32-bit target is but Lean's `usize` does not say. The message
needs no such bound: `tagged` passes the CTR and GHASH routines at most 3072
bytes of it at a time. The tag check rests on
`Rind/Armv7/CtEqual.lean`, which derives the compares' statements from the
axioms `Rind/Armv7/Generated/HolLight.lean` generates from their HOL Light
proofs; `#bv_axioms` in
`Rind/Armv7/Axioms.lean` admits only those, the crypto extension's, NEON's,
and `bv_decide`'s. Those theorems give armv7's AES-GCM rows, and `Rind/Armv7/AesModes.lean`'s
and the mode API's its AES-CTR, AES-CBC and AES header-protection ones, their ?,
unaudited, in `benchmarks/verified.toml`, whose rubric asks for functional correctness. The
crypto extension's and NEON's AES and GHASH routines also have HOL Light
proofs of secret-independent traces, but the bitsliced AES and the port of
aws-lc's integer GHASH that CPUs without NEON run have no
constant-time proof: `admin/ctgrind`'s no-NEON armv7 run checks them, and
`admin/ct-vartime` scans the armv7 release build.

AES-128, AES-192, and AES-256 on x86_64's AES-NI and SSE2 paths and on
both aarch64 paths, from `cipher::Aes` and the
header-protection API's `HeaderProtectionKey` to rind's key expansion and
block cipher in `Rind/X86_64/AesQuic.lean` and `Rind/X86_64/AesCipher.lean`, over each target's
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

- `dec_key_new_mode_spec` proves that a key of the algorithm's length
  holds the forward round keys on SSE2. On the AES instructions it holds
  `KeyExpansionEIC`'s round keys in reverse.
  On AArch64 without crypto, VPAES uses its own encoding of the reversed
  decryption schedule, as `Rind/Aarch64/VpaesSetKey.lean` proves.
- `aes_decrypt` proves that each backend computes `EqInvCipher`.

On x86_64 with AES-NI, the twelve programs that expand a key, encrypt or
decrypt one block, or invert a key schedule are rind's own assembly.
`Rind/X86_64/AesNi.lean` proves their results and constant time on the
unaudited RindIsa model, and `AesNiBridge.lean` carries them to Rust by the
rule `sysv_x86_64_call.aesni`. The three key schedules run the instructions of
verified-garbage's `vg_aes_expand_key_scratch_aesni`, without its branches on
the key's length. `AesNi.lean` proves that each program runs as
verified-garbage's does and applies its theorem, so its program is in the
proof but not in any statement.

On AArch64 with the crypto extension, `Rind/Aarch64/AesBlock.lean`
proves the six single-block programs store the round fold used by
`AesKey.lean`. It proves that the three forward expansions write all 11, 13
or 15 keys of Vale's `keyToRoundKeys`, and that the three for decryption,
which invert each round key as they make it, write `eqInvRoundKeys` in
reverse.

The CTR by-eight crypto-extension path uses three fixed-size assembly
programs, one for each key size, each looping over every 128-byte chunk.
`Rind/Aarch64/AesCtr8.lean` proves with a loop invariant over the chunks
that each program XORs every block of the chunks with the cipher of its
counter block, from the nonce and the 32-bit counter, whatever the upper
half of the counter's register holds.

`Rind/Aarch64/AesCbc.lean` proves exact stores and register preservation
for all six CBC kernels. Encryption keeps the chain without the last key
XOR in v31 and cancels it against the adjusted first key. Decryption
runs each of eight blocks through all its rounds in turn, reloads the
preceding ciphertext before overwriting it, and passes the last ciphertext
to the next eight-block group or the tail, one unrolled copy per block left.

`Rind/Aarch64/AesSail.lean` lifts all 21 programs through RET to paired
runs of their loaded words on Arm's Sail model, and shows that two calls
with the same pointers, counts and round count fetch and access the same
addresses, whatever their keys and data. The programs are proven on the
unaudited RindIsa model, which ArmPilot refines for these instructions,
AESD and AESIMC included. `admin/prove lean RindIsa.Rust` checks the
programs against the release ELF objects and `admin/prove bytes` compares
the Apple build.

The Aeneas adapters of the 21 calls are opaque. `admin/assembly-wrapper-bindings`
generates each call's descriptor from its Rust signature and program, and the
one rule `aapcs64_call.aes` says that a call returns what every Sail run of the
descriptor's program returns. `Rind/Aarch64/AesFfi.lean` gets each adapter's
result from that rule and the program's proof, and `AesKey.lean` and
`AesModesLow.lean` prove `generic::ctr::by8`'s single call, its padded tail and
the CBC modes over them. A key expansion's output is `MaybeUninit`, so the rule
promises nothing about its bytes on entry.

On x86_64 CPUs with SSSE3 but missing AES-NI, PCLMULQDQ or SSE4.1,
`Rind/X86_64/VpaesSetup.lean` proves the three key expansions in both
directions. A common cursor advances through the FIPS 197 words even
when decryption stores them backward. `VpaesSetKey.lean` proves both
entry points write the schedule and middle-round count and return zero.
Aeneas translates both key constructors, block calls, CTR32 and CBC.
`VpaesFfi.lean` proves that the constructors pass the correct bit count and
accept the return code. `VpaesModesFfi.lean` proves the CBC byte count and
the mode results. `VpaesBinding.lean` quotes the two key layouts and six assembly adapters.
`VpaesBlock.lean`, `VpaesCtr.lean` and `VpaesCbc.lean` prove both block
ciphers, wrapping CTR32 with its paired loop, and CBC in both directions.
`VpaesCt.lean` checks the assembly's branch and address traces with
public lengths, directions, pointers and round count. The Linux and
Mach-O byte checks bind the instructions, calls and constant tables.

`GhashSsse3Table.lean` proves that the translated Rust constructor
transposes the multiples of H into the rows `GhashSsse3.lean` uses to
prove the shuffle, reduction and block loop. `aes_gcm_new_ssse3` links
that table to vpaes encryption of zero. The two software tiers share
the proofs of GCM composition, including arbitrary IVs and truncated
tags, and of the higher-level AES operations.

On x86_64 CPUs without SSSE3, `low/generic/aes_nohw.rs` runs plain integer
Rust, so Aeneas translates all of it and no model of it or of an intrinsic is
trusted. In `Rind/X86_64/`, `AesNohw.lean` proves that the masked swaps
transpose two blocks into a lane's bit planes and back, and SubBytes and
MixColumns in both directions. `AesNohwRound.lean` adds ShiftRows and
AddRoundKey and states each step on a block. `AesNohwLanes.lean` proves the
loops that load, transform and store one or four lanes, and
`AesNohwCipher.lean` the rounds, including the reverse traversal of the
encryption keys against FIPS 197's equivalent inverse cipher.
`AesNohwKey.lean` proves that key setup produces the FIPS 197 key words at all
three sizes, and block encryption and decryption under them. `AesNohwCbc.lean`
proves CBC in both directions, and `AesNohwCtr.lean` and `AesModesLow.lean`
wrapping CTR down to the final byte.

`Rind/X86_64/AesGcmClmul.lean` proves the GHASH callback's padding, byte
order and length block given a correct whole-block hash.
`AesGcmComposed.lean` uses that contract to prove GCTR and the tag from
any initial counter, including ciphertext hashing on both paths, groups
of up to 24 × 128 bytes, and the final remainder. `GhashWide.lean` proves
that each masked integer product has at most 15 contributions per nibble,
so no carry reaches a retained bit. It restores the four low bits separately.
`GhashNohw.lean` proves the translated multiply against that polynomial
product. `GhashFold.lean` proves the reduction, key shift and whole-block
fold shared with Armv7. `aes_gcm_new_sse2` establishes both the key words and
the whole-block contract from the key bytes. The correspondence of the quoted
GCM iterators to Rust remains trusted. The proofs establish functional
correctness. The bitsliced AES and integer GHASH paths have constant-time
checks but no constant-time proof.
The x86_64 theorems that cover both hardware and SSE2 also rely on
`bv_decide`'s compiled certificate checker through the bitsliced cipher.

`aesBlock`, `aesHeaderMask`, and `aesBlockDecrypt` are those specs on bytes,
which `#guard`s check against FIPS 197's and RFC 9001's vectors. The theorems
assume `RunsAes`, or for a key already made only its entry guard.
On x86_64 the CPU checks select AES-NI, SSSE3 or SSE2.
On aarch64 either result selects a proven path. Both the hardware
and VPAES schedules represent the same key bytes.
The checks are opaque and independent of the input.

AES-CTR and AES-CBC on aarch64, from
`cipher::AesCtr`, `AesCbcEncryptingKey`, and `AesCbcDecryptingKey` down to
VPAES or rind's NEON CTR by 8 and CBC on the AES instructions, in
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
  encryption or decryption of it. Both assume the buffer is at most
  `isize::MAX` bytes, Rust's object-size bound, so that the assembly's
  buffers fit in the address space.
- `aes_cbc_encrypt_vec_spec` proves that a `Vec` with room for its PKCS#7
  padding becomes the CBC encryption of the padded message.
- `aes_cbc_decrypting_key_decrypt_spec`: with the same bound, whole blocks
  decrypt, and the message is returned if the PKCS#7 padding is good;
  otherwise decryption fails with the buffer zeroed, and a buffer of no or
  partial blocks fails unchanged.

On x86_64, `Rind/X86_64/AesModesApi.lean` proves the same over
`Rind/X86_64/AesModesLow.lean`, whose theorems `hw_ctr32_spec`,
`hw_cbc_encrypt_spec`, and `hw_cbc_decrypt_spec` restate rind's HOL Light
theorems of aws-lc's `aes_hw_ctr32_encrypt_blocks` and `aes_hw_cbc_encrypt`,
in `hol-light/x86_64/aes_hw_ctr32_encrypt_blocks.ml` and
`hol-light/x86_64/aes_hw_cbc_encrypt.ml`. `Rind/X86_64/AesHwCbcEnc.lean`
proves CBC encryption's serial loop again in Lean, with a leakage contract, on
VG's ungrounded model. The HOL Light theorem still carries the claim.
`admin/apple-bytes` checks the Apple build against the Linux objects.
With AVX2 and VAES, CTR from four blocks runs pyca/verified-garbage's
`vg_aes_ctr_vaes`, whose theorem
`Rind/X86_64/VgAesCtr.lean`'s `vg_aes_ctr_vaes_spec` restates, splitting each
call where the 32-bit counter wraps; and CBC decryption from sixteen runs
rind's `aes_cbc_decrypt_vaes`, which `Rind/X86_64/AesCbcVaesCorrect.lean`
proves meets `Rind.Spec.Cbc.aesDecryptInvContract` and
`Rind/X86_64/AesCbcVaesFfi.lean` binds to its Rust call. The CPU checks that
pick either path are opaque in `Rind/X86_64/AesModesCpu.lean`, so the theorems
cover either choice on the AES-NI path. On the SSE2 path the same API
proofs use the bitsliced mode proofs above.

AES key wrap on x86_64, aarch64 and the portable backend at both word sizes,
from `key_wrap::AesKek` to the block cipher and
its inverse, in `Rind/<Arch>/AesKw.lean`, against `Rind/AesKw.lean`'s SP 800-38F
transliteration, whose `#guard`s check RFC 3394's and RFC 5649's vectors.
`Rind/CryptolAesKwEq.lean` proves its AES-256 KW and KWP, `kwAE256`, `kwAD256`,
`kwpAE256` and `kwpAD256`, equal to the cryptol-specs aws-lc-verification
proves aws-lc's against, cipher and key expansion included. Each takes only the
lengths Cryptol's types do, which for KWP are plaintexts and ciphertexts below
`2^32` bytes. No audited spec covers AES-128 or AES-192 key wrap. The theorems:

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
  four above state, and `unwrap_key` returns the unwrapped key;
- `kek_unwrap_panic_free`: no `unwrap_key` call panics.

The Rust keeps the register A as eight big-endian bytes, so the proofs need no
model of a native-endian conversion. `AesKek` takes only slices, so the MCU's
theorems need no `Vec` bound. The unwraps' integrity check rests on the constant-time compares' contracts
(`Rind/X86_64/CtEqual.lean`, `Rind/Aarch64/CtEqualBindings.lean`, and
`Rind/Portable/CtEqual.lean`).
On x86_64 and the portable backend, KW and KWP also rely on `bv_decide`'s compiled certificate
checker through the bitsliced AES.
