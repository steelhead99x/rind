# Assembly proofs on AArch64

- [Rind/Aarch64/BnMulMont.lean](../Rind/Aarch64/BnMulMont.lean) proves
  `bn_mul_mont_generic_correct` from the dispatch through return for
  `2 ≤ k < 2^58` with `k` not divisible by four. The read-only inputs can
  overlap. The output and the `8k + 72` bytes below the aligned stack
  pointer must be disjoint from each other and the inputs. Given the
  inverse word, the routine preserves the callee-saved registers and
  returns 1. If `a·b ≤ 2^(64k)·m`, it writes the Montgomery product.
  Only X0–X5 and SP are public in the branch and address trace proof.
  The `BnMont*` modules share the word arithmetic in `Rind/Word64.lean`,
  the pass recurrence in `Rind/MontPass.lean` and the final subtraction in
  `Rind/MontSub.lean` with x86_64.
- [Rind/Aarch64/BnMulMontJoin.lean](../Rind/Aarch64/BnMulMontJoin.lean) proves `bn_mul_mont_correct` by joining the generic, 4x and sqr8x paths, and `bn_mul_mont_sail` lifts it to Arm's Sail model through `BnMontSail`'s `SailRun` and `SailCT`. The wrapper applies `aapcs64_call.rsamont` to the Sail theorem, so the call boundary trusts Sail's semantics, the `RindRelated` entry and exit correspondence and the loaded words `admin/linked-words` checks, not RindIsa's. Its entry conditions are in [RsaMontBinding.lean](../Rind/Aarch64/RsaMontBinding.lean). The binding retains trusted Linux and macOS user-space address bounds for the 4x path's `x + 32` and `m + 32`: the [maintainer approved](https://github.com/kixel-ai/rind/pull/934#issuecomment-7405171090) Linux's, and on arm64 macOS [XNU sets the maximum user address](https://github.com/apple-oss-distributions/xnu/blob/f6217f891ac0bb64f3d375211650a4c1ff8ca1ea/osfmk/mach/arm/vm_param.h#L129-L139) to `0x00007ffffe000000`, leaving room even with a tagged top byte.
- [Rind/Aarch64/BnMul4xMont.lean](../Rind/Aarch64/BnMul4xMont.lean) proves
  `bn_mul4x_mont_correct` for the same program when `k < 2^58` is a nonzero
  multiple of four, except a multiple of eight with `x = y`, which squares.
  It covers the dispatch, `__bn_mul4x_mont` and the return, with the same
  result, inverse, alignment and register conditions as the generic theorem
  and the same public inputs. Its frame is the `8k + 160` bytes below the
  stack pointer, disjoint from the output and the inputs. `x + 32` and
  `m + 32` must not wrap, since the code reads the carry of adding 32 to
  those pointers. The `BnMont4x*` modules fold four words of `y` per row.
- [Rind/Aarch64/BnSqr8xMont.lean](../Rind/Aarch64/BnSqr8xMont.lean) proves
  `bn_sqr8x_mont_correct` when the input pointers coincide and `k < 2^58`
  is a positive multiple of eight. The triangle of cross-products, doubled
  and added to the diagonal squares, gives the full input square before
  reduction. With a valid inverse and `a² ≤ 2^(64k)·m`, both exits write
  the Montgomery square. The aligned `16k + 128` byte frame must be
  separate from all buffers and the output separate from the modulus.
  The output can overlap the input. The branch and address trace needs
  only the public arguments, alignment, width and memory permissions.
- [BnMontSail.lean](../Rind/Aarch64/BnMontSail.lean) lifts all three paths to
  paired Sail runs through RET. Every graph label is checked against
  `BnMulMont.code`. Equal model traces determine the same fetched PCs and
  data addresses. The square also retains its weaker trace precondition.
  `SailRun` and `SailCT` in
  [BnMontSailLayout.lean](../Rind/Aarch64/BnMontSailLayout.lean) restate a graph run and its leakage over the
  machine's own runs from every related, loaded entry.
- [BignumSail.lean](../Rind/Aarch64/BignumSail.lean) combines termination
  and taint proofs for the eight inline bignum blocks. Each run needs
  permission for every limb in its aligned, non-wrapping buffers.
  [BignumModinv.lean](../Rind/Aarch64/BignumModinv.lean) also requires
  `k < 2^57`, three k-limb scratch buffers and 32 writable bytes below
  a 16-byte-aligned SP, including the stack saves when k is zero.
  The equal Sail traces end just before RET. The first B.NE of `bignum_eq` implements the
  inverted entry test and doubles as the loop latch. Both sets of lifts
  assume related initial states and the emitted words loaded at entry.

- `Rind/Aarch64/CompareAsm.lean` proves both fixed-register comparison
  blocks in `low::aarch64::cpu`. The 16-byte comparison reads only registers,
  preserves flags, and changes only x0 and x1. The byte loop reads the
  shorter prefix of each slice, including when they overlap or are empty.
  Its addresses and branches depend only on the pointers and length, even
  for an arbitrary initial accumulator. Starting from zero, the accumulator
  stays below 256. Both blocks return zero exactly for equal inputs over
  the compared length. `CompareBinding.lean` binds the register pairs.
  `CompareBridge.lean` binds the byte reads to the Rust arguments and the
  low byte to the `u8` result. `CompareSail.lean` lifts both to Arm's Sail
  model up to the word after each block, which the generated bindings read.

- `Rind/Aarch64/BignumEqCt.lean` proves `VG.ConstantTime` for s2n-bignum's
  `bignum_eq` inline block, `RindIsa/AArch64/BignumEq.lean`, through its
  last instruction before RET. The lengths m and n (x0, x2) and the limbs'
  addresses (x1, x3) are public. Any limbs give the same branches and
  addresses for m < n, m > n, m = n and zero lengths. `Taint.lean`'s
  `check` proves it. The functional contract stays upstream's
  `BIGNUM_EQ_CORRECT` in `Generated/S2nBignum.lean`, and the existing byte
  and constant-time checks stay.

- `Rind/Aarch64/BignumCmpLtCt.lean` proves the same for `bignum_cmp_lt`,
  s2n-bignum's `bignum_lt`, `RindIsa/AArch64/BignumCmpLt.lean`: the whole
  inline block, whose first RET is a B to its end. The public inputs are
  bignum_eq's. The limbs reach only x5, x6, the flags after the first limb
  comparison and the result. The contract stays `BIGNUM_LT_CORRECT`.

- `Rind/Aarch64/BignumMuxCt.lean` proves the same for `bignum_mux`'s
  inline block, `RindIsa/AArch64/BignumMux.lean`, including k = 0. The
  length k (x1) and the addresses of z, x and y (x2 to x4) are public; the
  selector p (x0) is not. The contract stays `BIGNUM_MUX_CORRECT`.

- `Rind/Aarch64/BignumModAddCt.lean` and `BignumModSubCt.lean` prove the
  same for `bignum_modadd`'s and `bignum_modsub`'s inline blocks,
  `RindIsa/AArch64/BignumModAdd.lean` and `BignumModSub.lean`, including
  k = 0. The length k (x0) and the addresses of z, x, y and m (x1 to x4)
  are public. The contracts stay `BIGNUM_MODADD_CORRECT` and
  `BIGNUM_MODSUB_CORRECT`. `BignumDemontCt.lean` and
  `BignumMontmulCt.lean` prove the same trace equality for the generic
  Montgomery blocks, including k = 0 and k = 1. Only SP, the length and
  the pointers must agree (x0–x3 for `bignum_demont`, x0–x4 for
  `bignum_montmul`). `BignumModinvCt.lean` proves the same for
  `bignum_modinv`'s block, `RindIsa/AArch64/BignumModinv.lean`, whose
  length, output, input, modulus and scratch pointers (x0–x4) must agree.
  All three blocks are in `Rind.AArch64.provenBlocks` for byte checks and
  cosimulation.

- `Rind/Aarch64/MixAsm.lean` proves the complete inline P-256 and P-384
  mixed additions execute with an address trace determined by x0–x2 and SP.
  The cores write only the result and six temporary field elements.
  The surrounding blocks restore SP after using 192 or 352 bytes of stack,
  including P-384's saves of x19–x26. `MixCore.lean` checks register, flag
  and memory dependencies through every instruction. With the Jacobian
  input and affine x fixed, the output z is independent of affine y.
  `MixSail.lean` lifts both blocks to Arm's Sail model, up to the word after each.
  `MixBinding.lean` binds this fact to the arrays in the Rust wrappers, and
  `MixWitness.lean` lays out every call the binding admits.
  `Rind/NistMixAdd.lean` and `Rind/Aarch64/S2nNist.lean` use s2n-bignum's
  unequal-point theorem, which accepts any reduced coordinates. For equal
  or opposite inputs, change the affine y to a different decoded value at
  the same x. The sum is then infinity, so its reduced z is zero, and the
  original operation has the same z. This also covers y equal to zero.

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

- `Rind/Aarch64/Sha256ScalarAsm.lean` proves the same block result, ABI
  preservation and leakage bound for `sha256_block_data_order_nohw` on
  nonempty inputs whose byte count fits in 64 bits. `Sha256Sail.lean` lifts both,
  and `Sha256x4Asm.lean`'s four lanes, to Arm's Sail model. The wrapper axioms
  take slices below 2^63 bytes, or 2^61 for each of the four lanes, so that
  `Sha256Witness.lean` can lay out every call they admit. The scalar code uses
  144 bytes of stack. It writes the state after each block, so the state
  must be separate from the blocks and table. The proof tracks all sixteen
  schedule words through the registers and four spill slots. It checks
  the zero after the 64 constants that ends the round loop, and supplies a
  concrete entry state.

- `Rind/Aarch64/Vpaes.lean` proves the register-only schedule transform,
  AES-192 smear, low round and full round. It checks the change of basis
  and substitution on all 256 byte values and proves that the helpers have
  empty branch and address traces. `VpaesPreheat.lean` proves the three
  sets of table loads, reading rows of VPAES_CONSTS at the addends in
  the checked relocations. `VpaesCt.lean` proves that both directions'
  one- and two-block cores leak only public information. The address of
  the schedule, its four-byte round count, the stack pointer and the
  address of VPAES_CONSTS may be public. The cores share a loop entry
  and tail, which the encoder checks are identical before emitting the
  jump to the shared code.

- `Rind/Aarch64/VpaesSetKey.lean` proves that both key setup calls return
  zero and store the public round count and every round key in the layout
  the cores read. `VpaesBlock.lean` proves the single-block calls against
  FIPS 197, including in-place decryption. `VpaesModes.lean` proves the
  in-place CTR and CBC calls for zero, odd and even block counts. It
  tracks the wrapping big-endian counter or CBC chain and the stack frame
  across the one- and two-block helpers. The public layout determines the
  trace. The model's helper calls allow linker veneers to clobber x16, x17 and
  flags, but `aapcs64_call.vpaes` covers only BLs that go straight to their
  helper. The count lives in x12, which the importer checks no helper uses.

- Aeneas translates the VPAES key constructors, block calls, CTR32 and
  CBC, and the NEON GHASH table and fold. `Aes/AssemblyExternal.lean`
  leaves their eight raw-pointer adapters opaque, and PMULL GHASH's two.
  `VpaesBinding.lean` quotes the eight and the key and table layouts, and
  binds each call's arguments to its assembly entry state under the `aapcs64_call.vpaes` and
  `aapcs64_call.ghashneon` axioms, which read runs on Arm's Sail model and whose
  buffers stay below Rust's object bound of 2^63 bytes. `VpaesFfi.lean` proves that the
  constructors pass the correct bit count and accept the return code, and
  the block, CTR, CBC and GHASH results. `GhashDispatch.lean` proves the
  zero-padded tail. The assembly proofs cover Linux objects. Apple's
  release targets enable crypto at compile time and omit the software key
  setup and scalar SHA-256.

- `Rind/Aarch64/Taint.lean`: `constantTime_of_check`, that a program of
  rind's AArch64 model that `check` accepts is constant-time (VG's
  `ConstantTime`) for two states agreeing on the registers it starts from,
  the stack pointer, and the statics it names. `check` tracks which
  general-purpose registers, and whether the flags, agree between two such
  runs, finds each loop's invariant by iterating to a fixed point, treats
  memory and the vector registers as secret, and fails at an address or
  branch condition it cannot show agrees or an instruction it does not know.

- `Rind/Aarch64/GhashNeonInit.lean` proves that `gcm_init_neon` loads
  the two little-endian words of H, high word first as `NeonTable::new`
  passes them, and writes s2n-bignum's `ghashTwist H` to the table.
  The proof limits writes to that 16-byte entry and preserves every
  general register and all but six scratch vector registers.

- `Rind/Aarch64/GhashNeonProduct.lean` proves that eight byte-lane PMULLs
  and the shuffles around them compute one 64-bit carry-less product.
  `GhashNeonReduce.lean` proves the shifts and XORs that reduce the three
  Karatsuba terms compute the same two folds as Vale's `reduceModel`.
  `GhashNeonBlock.lean` uses both results to prove one loop iteration.
  `GhashNeon.lean` proves that, given the twisted key, the static masks,
  and a nonempty sequence of whole blocks, `gcm_ghash_neon` terminates
  and writes SP 800-38D's GHASH from the supplied accumulator in network
  byte order. It changes no other memory. The Rust wrapper handles empty
  input before the call.

- `Rind/Aarch64/GhashNeonCt.lean` proves that two completed calls to
  `gcm_init_neon` take the same branches and access the same addresses
  when the two pointers and stack pointer agree. It proves the same for
  `gcm_ghash_neon` given the three pointers, byte count, stack pointer
  and mask address. `admin/prove lean` matches both programs in
  `RindIsa/AArch64/GhashNeon.lean` to the emitted functions. BINSEC uses
  the update theorem at the call and treats all 16 output bytes as secret.
  `GhashNeonSail.lean` lifts both functions' results and traces to Arm's Sail
  model, whose runs `aapcs64_call.ghashneon` reads.

- `Rind/Aarch64/GhashPmullAsm.lean` proves rind's PMULL GHASH, whose
  programs `RindIsa/AArch64/GhashPmull.lean` transcribes. `gcm_init_pmull`
  writes s2n-bignum's `htable8` of the twisted key, H to H^8 and their
  middle terms, and nothing else (`init_correct`). `gcm_ghash_pmull` replaces
  the hash with SP 800-38D's GHASH of any number of whole blocks, none
  included (`gcm_ghash_pmull_correct`): an invariant over its eight-block
  loop and over the rest, each group multiplied by descending powers and
  reduced once. `GhashPmullSteps.lean` proves one lemma for each assembler
  macro the routines are made of. `init_constant_time` and `constant_time`
  prove that the branches and addresses depend only on the pointers and the
  block count. The routines need no stack or static. `GhashPmullSail.lean`
  lifts both to Arm's Sail model. `GhashPmullBinding.lean` quotes the two
  adapters and binds their arguments under `aapcs64_call.ghashpmull`, which
  reads those Sail runs, over `GhashPmullLayout.lean` rather than the
  execution proof.
  `AsmRuns.lean` holds the run and register-frame lemmas these proofs share
  with the AES kernels'.

- `Rind/Aarch64/AesGcmShortAsm.lean` proves rind's six one-pass routines for
  short AES-GCM messages, whose programs `RindIsa/AArch64/AesGcmShort.lean`
  transcribes, for any AAD and message length. `correct` proves that a run
  leaves in place the message XORed with the keystream from the second
  counter block, returns SP 800-38D's GHASH of the padded AAD and ciphertext
  and the length block, XORed with the AES encryption of the first counter
  block, and changes no other memory. `AesGcmShortSteps.lean` proves one lemma for each assembler
  macro, `AesGcmShortInv.lean` states the invariant the loops keep, and
  `AesGcmShortBlocks.lean` and `AesGcmShortPartial.lean` prove the whole
  blocks and the last partial one keep it. `constant_time` proves that the
  branches and addresses depend only on the pointers and the two lengths.
  `AesGcmShortSail.lean` lifts both to Arm's Sail model, whose runs
  `aapcs64_call.aesgcmshort` reads over `AesGcmShortBinding.lean`'s quoted
  adapters.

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
  The generated proofs for `seal_aws_lc` and `open_aws_lc` apply `aapcs64_call.chacha20poly1305`
  with the register and memory layouts in `ChaCha20Poly1305Binding.lean`, to
  `seal_sail` and `open_sail` in `ChaCha20Poly1305Sail.lean`, which lift both
  theorems to Arm's Sail model.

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
  whose programs `RindIsa/AArch64/AesGcm8x192.lean` transcribes. From a state
  `LoopPre` holds of (the thirteen lane round keys at `x11`, s2n-bignum's `htable8` of the twisted GHASH key at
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
  `LoopInv` holds at iteration `m + 1`. The comparison is unsigned so a
  non-wrapping buffer may span address `2^63`.

- `Rind/Aarch64/AesGcm8x192Frame.lean` proves the save and restore of
  the 80-byte frame. `AesGcm8x192Prologue.lean` proves the initial counter
  streams and the address of the first tail byte for both directions.
  `AesGcm8x192First.lean` and `AesGcm8x192Delayed.lean` prove the first
  eight stores, how many groups the main loop runs and how its delayed
  GHASH consumes ciphertext. `AesGcm8x192Memory.lean` relates those stores
  to the blockwise output. `AesGcm8x192Vector.lean` and
  `AesGcm8x192Slices.lean` split the vector registers into the lanes each
  instruction reads, so `AesGcm8x192PrepretailEnc.lean` and
  `AesGcm8x192PrepretailDec.lean` prove the prepretail, which hashes the
  last full group while it computes the tail's eight streams, and
  `AesGcm8x192Full.lean` composes the first group, the main loop, and the
  prepretail (`full_ok`). `AesGcm8x192Entry.lean` proves the tail's first
  block (`tail_ok`); `AesGcm8x192Tail.lean` states the tail's invariant
  (`TailInv`), which `AesGcm8x192Steps.lean` and `AesGcm8x192Shifts.lean`
  carry through each step of the one-to-eight-block chain and
  `AesGcm8x192Chain.lean` composes (`chain_ok`); `AesGcm8x192Last.lean` and
  `AesGcm8x192TailEnd.lean` prove the final block from the accumulated
  products, including the counter and tag stores, and that its hash is SP
  800-38D's GHASH (`tailEnd_ok`).

- `Rind/Aarch64/AesGcm8x192Asm.lean` checks both complete programs for
  constant time. The public inputs are the pointers and bit count in
  `x0`–`x6` and the stack pointer.

- `Rind/Aarch64/AesGcm8x192Kernel.lean`: `enc_correct` and `dec_correct`.
  From a state `KernelPre` holds of (`0 < n < 2^57` whole blocks in place
  at `x0` and `x2`, `x1` their length in bits, the tag at `x3`, the counter
  block at `x4`, the 13 lane round keys at `x5` and the table of the twisted
  hash key's powers at `x6` readable, the blocks, tag, counter block, and
  the 80 bytes below the 16-byte aligned stack pointer writable, and the
  regions apart as distinct Rust objects and the free stack are),
  `encProg` and `decProg` end in a state `KernelPost` relates it to: each
  block XORed with AES-192 of its counter block, the tag SP 800-38D's GHASH
  of the ciphertext from the tag it held, the counter block advanced by
  `n`, the rest of memory unchanged, and the registers AAPCS64 makes the
  callee keep, with `x29`, as they were. Each also states the program's
  constant time and a state `KernelPre` holds of (`witness_pre`).
  `AesGcm8x192Sail.lean` lifts both to Arm's Sail model, whose runs
  `aapcs64_call.aesgcm` reads, and `Rind/Aarch64/AesGcm192.lean` proves the
  wrapper contracts from them. `AesGcm8x192Witness.lean` proves that every call
  the rule admits has an entry state, a loaded machine in that state, and a
  readback.
