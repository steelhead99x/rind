# HOL Light proofs on armv7

- `armv7/ct_compare_16.ml` and `armv7/ct_compare_bytes.ml`: `CT_COMPARE_16_CORRECT` and `CT_COMPARE_BYTES_CORRECT`,
  that the blocks in `low::arm::cpu::ct_compare_16` and `ct_compare_bytes` return zero exactly when their inputs are equal,
  and `CT_COMPARE_16_SAFE` and `CT_COMPARE_BYTES_SAFE`, in s2n-bignum's style,
  that their trace of loads and branches is a function of the addresses and
  length alone, each load in bounds. They are A32 routines in a
  `global_asm!`. `admin/prove` finds them by their symbols without rind's
  version, and the
  theorems, on the fork's AArch32 model below, cover each from entry to
  return for a caller in A32 or T32, so every armv7 target, the Thumb-2
  Rust of `armv7-linux-androideabi` and the `thumbv7` targets included,
  runs the code they are about. `ct_compare_bytes` saves R4 and LR in the
  8 bytes below SP, which its theorems assume aligned, below 2^32, and
  apart from the code and, for `CT_COMPARE_BYTES_CORRECT`, the strings.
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
  `admin/hol-axioms-armv7` generates an axiom from each functional theorem
  about the wrappers `init` and `ghash_blocks`, `Rind/Armv7/GhashNeon.lean`
  proves `NeonTable::new` and `NeonTable::ghash` from them, and
  `Rind/Armv7/AesGcm.lean`'s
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
  integer routines from entry through return with the 120 and 360 bytes
  below the stack pointer that their frames use. The three functional
  theorems express the message as big-endian word reads and the state as
  little-endian word reads. The NEON routine aligns its frame down to 16 bytes, so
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
  `Rind/Armv7/Sha1Entry.lean` derives the three wrapper contracts from
  `Rind/Armv7/Generated/HolLight.lean`, over `Rind/HolSha1.lean`'s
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
  `Rind/Armv7/Sha256Entry.lean` derives the three wrapper contracts from
  the generated axioms and proves that the Rust block dispatch computes the FIPS 180-4 block
  function on every armv7 CPU, including its empty-input return.
  `Rind/Armv7/ShaBlocks.lean` composes the dispatch with the padded tail.
  The generated `Rind/Armv7/Sha.lean` then proves the SHA-256 `Hash` impl,
  including streaming updates and finalization. The lines `Sha.lean` and
  `Blockwise.lean` mark armv7's add a hypothesis that each slice a call
  takes is under 2^32 bytes, the routines' length limit, rather than
  assuming the platform's word size; the accumulated byte count can exceed
  it.
  `Rind/Armv7/DigestApi.lean` composes that proof through the public digest
  dispatch. `sha256_context` covers the `SHA256` static, `Context::new`, any
  partition of a message into `update` calls, and the bytes `finish` returns
  through `Digest::as_ref`. The shared `Context.finish_reset_spec` carries
  each digest result over to `finish_reset` and proves the context is fresh.
  `admin/prove` derives its dispatch model from the
  x86_64 model whose Rust quotes it checks. `Rind/Armv7/Axioms.lean` checks
  the new theorems use only the generated SHA-256 assembly axioms
  beyond Lean's axioms.
  HMAC over SHA-1 and SHA-256 composes both `Hash` impls' proofs: the
  generated `Rind/Armv7/Hmac.lean`, `HmacDispatch.lean`, and `HmacApi.lean`
  are x86_64's with the target renamed and with only the SHA-1 and SHA-256
  statics, keys, and computations in the HMAC API model. The digest model
  also covers the SHA-512 family. The HMAC proofs cover `Key::new` with keys of any
  length, `sign`, `verify`, updates, `Context::sign`, keyed restart with
  `Context::sign_reset`, and cloning the
  streaming state under a `Context` on every armv7 CPU, and
  `Rind/Armv7/Axioms.lean` checks they rest only on the SHA-1 and SHA-256
  generated axioms above and, for `verify`, the constant-time compares'.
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
  target. `Rind/Armv7/Sha512Entry.lean` derives the contract of
  `compress_neon` from its generated axiom. For the integer routine,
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
- `VPAES_DECRYPT_KEY_TO_BSAES_FIPS197_SUBROUTINE_CORRECT` in
  `armv7/vpaes_decrypt_key_to_bsaes.ml` proves the matching conversion for
  `NeonDecKey::new`. The source contains equivalent inverse keys in
  decryption order. The routine undoes the byte transform and the row
  permutations, then writes `bsaes_schedule` and the round count plus one.
  `VPAES_DECRYPT_KEY_TO_BSAES_SAFE` proves the trace and memory bounds.
- `armv7/vpaes_set_decrypt_key.ml` proves the three
  `VPAES_SET_DECRYPT_KEY_*_SUBROUTINE_CORRECT` theorems for AES-128,
  AES-192, and AES-256. They reuse the encryption expansion, writing the
  keys in reverse order with InvMixColumns applied to the middle keys.
  The expansion loop leaves zero in R0. `VPAES_SET_DECRYPT_KEY_SAFE`
  proves the trace and memory bounds.
- `VPAES_DECRYPT_FIPS197_SUBROUTINE_CORRECT` in `armv7/vpaes_decrypt.ml`
  proves the single-block inverse cipher under that schedule. The four
  lookup pairs contribute the coefficients of InvMixColumns.
  `VPAES_DECRYPT_SAFE` proves the trace and memory bounds. Both theorems
  allow the input and output to alias.
- `BSAES_DECRYPT8_ALT_CORRECT` in `armv7/bsaes_cbc_encrypt.ml` proves the
  eight parallel inverse ciphers after the first key and shuffle loads.
  The inverse S-box proof checks each bit of the circuit against its
  truth table. `BSAES_DECRYPT8_CORE_SAFE` covers the trace from entry.
  `AES_EQ_INV_CIPHER` in `armv7/neon_aes_inverse.ml` relates their round
  order to `aesv8_decrypt` for each AES key size.
- `BSAES_CBC_ENCRYPT_SUBROUTINE_CORRECT` in the same CBC file proves
  in-place CBC decryption for eight or more blocks with remainder 0, 6,
  or 7 modulo eight. The caller supplies a byte count and a writable IV.
  The routine returns the last original ciphertext in the IV.
  `BSAES_CBC_ENCRYPT_SAFE` proves that every access stays in bounds and
  the public counts and addresses determine the trace through return.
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
- `Rind/Armv7/AesNeon.lean` derives the contracts for both translated
  constructors, `NeonKey::new` and `NeonDecKey::new`, from the axioms
  `admin/hol-axioms-armv7` generates for `Schedule::vpaes`,
  `Schedule::to_bsaes`, `Schedule::vpaes_dec`, and `Schedule::to_bsaes_dec`.
  It uses the generated block, CTR32 and CBC contracts to prove both
  ciphers and their key schedules agree with Vale. `Rind/Armv7/AesSpec.lean`
  transliterates the HOL Light definitions, leaving opaque the byte
  transforms each vpaes schedule applies to link key setup to the ciphers.
  `Rind/Armv7/AesGcm.lean` proves that the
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
  `armv7/aes_ctr32_spec.ml`. From the axioms `admin/hol-axioms-armv7`
  generates, `Rind/Armv7/AesHw.lean` restates the AES theorems about the Rust
  wrappers and `Rind/Armv7/GhashV8.lean` proves `GhashTable`, and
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
  `Rind/Armv7/ChaCha20Cipher.lean` proves the dispatch's result over the
  axioms `admin/hol-axioms-armv7` generates from both correctness theorems;
  its module doc names both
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
- `armv7/bn_mul_mont_nohw.ml` and `armv7/bn_mul8x_mont_neon.ml`, over the
  little-endian word load lemma of `armv7/montgomery.ml`:
  `BN_MUL_MONT_NOHW_SUBROUTINE_CORRECT` and
  `BN_MUL8X_MONT_NEON_SUBROUTINE_CORRECT`, rind's proofs that aws-lc's
  Montgomery multiplication routines in `low::arm::mont`, from entry to
  return for an A32 or T32 caller with `k` 32-bit words, write
  `x * y / 2^(32k) mod m` to the output when `x * y <= 2^(32k) * m`, given
  `-m^-1 mod 2^32`. The integer theorem covers `k >= 2`, with a frame of
  `4k + 52` bytes below SP and the two stack arguments above it, and
  `BN_MUL_MONT_NOHW_SUBROUTINE_SAFE` proves its trace depends only on the
  pointers, `k`, SP, and the code and return addresses. The NEON theorem
  covers `k` a multiple of eight below 8192, the most for which each
  column's two 64-bit lanes, worth `L + 2^16 H`, stay below `2^63`; it may
  write the `16k + 288` bytes below SP and reads the stack arguments above
  them. `BN_MUL8X_MONT_NEON_SUBROUTINE_SAFE` proves its trace, too,
  depends only on the pointers, `k`, SP, and the code and return addresses.
  `admin/hol-axioms-armv7` generates both results in
  `Rind/Armv7/Generated/RsaMont.lean`, reading each operand's `4k` byte
  prefix with `readLimbs` under the hypothesis that its slice spans it, and
  checks each frame against the manifest's linear bound. `Rind/Armv7/Mont.lean`
  derives `mont.nohw` and `mont.neon` from them, checks the little-endian
  32-bit limbs against Rust's 64-bit words and proves `mont_mul` and
  `mont_sqr` for RSA widths through 8192 bits. When the integer routine
  writes one fewer limb, `Rind/Armv7/MontReduce.lean` proves that
  `reduce_limb` ignores the stale high half and divides by the missing
  factor of `2^32` modulo the modulus.
  `Rind/Armv7/Rsa.lean` supplies the products to the public exponentiation
  and verification proofs shared with the portable backend. These cover
  PKCS#1 v1.5 with SHA-1, SHA-256, SHA-384 and SHA-512 and PSS with the
  three SHA-2 hashes. As in the ARMv7 hash proofs, the input message
  slice must be shorter than `2^32` bytes. The signature API proof covers all six SHA-2 statics,
  PKCS#1 and SPKI public key loading and loading from components.
  `Rind/Armv7/Rsa/Axioms.lean` pins their dependencies. The products also
  apply to private primes. The proof stops short of RSA signing on armv7.
