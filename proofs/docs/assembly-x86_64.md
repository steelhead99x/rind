# Assembly proofs on x86_64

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
- `Rind/X86_64/MixAddProof.lean` proves execution, the register and memory
  frame, and constant-time leakage of the inline `p256_montjmixadd` and
  `p384_montjmixadd` blocks and both `_alt` variants. Only the three
  argument addresses and stack pointer are public. The buffers may
  overlap. The proof covers the saves and restores and shows that a caller's
  return slot outside the output is preserved. The blocks end before the
  return. `MixAddRun.lean` proves that any two executions with the same
  Jacobian input and affine x have the same output z, and `MixAddBridge.lean`
  carries that to Rust through the generated descriptions. `Rind/NistMixAdd.lean`
  supplies a different affine y with the same x. For equal or opposite
  inputs, the modified sum is infinity. The upstream theorem accepts any
  reduced coordinates for unequal points, so `Rind/X86_64/S2nNist.lean`
  derives z = 0 for the modified inputs and transfers it to the originals.

- `Rind/X86_64/MontNohwProof.lean` proves `bn_mul_mont_nohw_correct`
  for aws-lc's scalar Montgomery multiplication. It shares the 4x
  multiplier's arithmetic, stack walk and register restoration. Its
  first and inner loops jump into the middle of the body. RindIsa emits
  one copy of the entry block and test after checking that the two
  visits agree. The proof covers both the initial test and every back
  edge, including the two-word case that skips the aligned head.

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
  `Mul4x*` files build it. `Mul4xModel` and `Mul4xSub` re-export the shared
  pass and subtraction lemmas. `Mul4xRun` supplies the block tactics that
  `Mulx4x*` and `Sqrx8x*` share. `Mul4xAsm` and `Mul4xHeadAsm` define the
  blocks. `Mul4xHead` proves the prologue and page walk, `Mul4xLoop` and
  `Mul4xOuter` prove the passes, and `Mul4xTailAsm` and `Mul4xFinal` cover
  subtraction and the constant-time copy.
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
  `Rind/MontSub.lean`'s selection.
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

- `Rind/X86_64/Sha1Proof.lean`: `sha1.correct`, that
  `low::x86_64::sha1::sha1_block_data_order_nohw`, aws-lc's integer SHA-1
  (`RindIsa/X86_64/Sha1.lean`), run from a state its `Pre` holds of (at least
  one block to read, writes to the state only, both outside the 175 bytes below
  the stack pointer it owns, the most its 64-byte aligned frame can take, and
  apart from each other), folds FIPS 180-4's `sha1.compress` over the blocks,
  changes no other memory outside that frame and no register SysV makes the
  callee save; that its trace is a function of its pointers, block count and
  stack pointer (`ConstantTime`); and that some state meets `Pre`. `Sha1Round`
  proves one round and its message word for every place the unrolled code gives
  the five working variables, `Sha1Block` the 80 rounds, and `Sha1Loop` the
  feed-forward and the loop over the blocks. `Kraken/Sha1.lean` binds it to its
  linked text and, through `Kraken/Returns.lean`, to Kraken's run of its `ret`
  back to the caller.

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
  blocks of the translated Rust key table via `VaesInitBinding.lean`. The
  constructor
  theorems prove `VaesKernel::low_powers` (the table's H^8 down to H^1, read
  in place) is the PCLMULQDQ `Clmul` view on both tiers, the AVX2 path
  supplies Vale's short-open table, and the AVX-512 path supplies the sixteen
  powers the by-16 path uses.

- `Rind/X86_64/VaesRound.lean`: VG's AES instruction semantics compute
  Vale's middle and final AES rounds, with agreement on all 256 S-box
  inputs checked in Lean. The byte shuffle reverses a lane and packed
  addition increments its low counter word modulo 2^32.

- `Rind/X86_64/RattleMatch.lean`: Rind's models of `vpmadd52luq`,
  `vpmadd52huq`, `vaesenc` and `vaesenclast` leave the same value in the
  destination register as [Rattle](../upstream-statements/README.md)'s, for
  every operand value, in every unmasked VEX and EVEX form of the model.
  Rattle is unaudited, so this is a second source and earns no mark. It
  leaves out how memory is read, the cleared bits above the operand,
  encoding, faults and timing.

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

- `Rind/X86_64/AesHwCbcEnc.lean`: the serial loop of aws-lc's AES-NI CBC
  encryption, `RindIsa/X86_64/AesHwCbc.lean`'s `encLoop`, bytes `0x30` to
  `0x70` of `low::x86_64::aes_cbc::aes_hw_cbc_encrypt`. `encLoop_run` proves
  it encrypts the blocks in place, and `encLoop_constant_time` that its
  branches and addresses depend only on the pointers, length and round count.
  XORPS, AESENC and AESENCLAST have no Kraken witness, so HOL Light's theorem
  of the whole function still carries the claim.

- `Rind/X86_64/AesGcmAvx512Asm.lean`: the same of rind's copies of
  BoringSSL's AVX-512 update kernels, `RindIsa/X86_64/AesGcmAvx512.lean`'s
  `encUpdate` and `decUpdate`, which mask their last partial vector's load
  and store: they take the same branches, addresses, and masks. `check`
  follows the opmask registers, which only `kmovq` and `vpcmpq` write, as it
  does the general registers.

- `Rind/X86_64/CompareAsm.lean` proves the two comparisons in
  `low::x86_64::cpu`. The fixed block compares two pairs of 64-bit words
  without branching or reading memory. The byte loop reads both shorter
  prefixes and exits before the first load when the length is zero. Its
  trace depends only on the addresses and length. Both blocks preserve
  memory and return zero exactly on equality, and the byte loop keeps
  its accumulator below 256 when initialized to zero. The fixed block
  may change RAX, RCX and arithmetic flags. The loop may also change RDI,
  RSI, RDX and R8. `CtEqual.lean` carries the fixed block's proof to Rust
  through its generated description, and `CompareBridge.lean` maps the byte
  loop's operands to registers. The layout shares the loop's `cmp`/`je` header to reproduce the emitted bytes.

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
  computes. `Rind/X86_64/ChaCha20Poly1305Correct.lean` combines those
  traces with the four functional proofs and a concrete entry witness.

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
  `MasksY`), which the whole program's proof discharges from the static.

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

- `Rind/X86_64/ChaCha20Poly1305Interleave.lean` proves that the scalar
  and vector subsequences of a fused block can run separately. The scalar
  run supplies the general registers and flags, the vector run the vector
  registers and memory. Both use the same frame pointer. Every scalar load
  in the trace must miss the vector spill slot. `ChaCha20Poly1305Schedule`
  checks the subsequences against the generated main rounds and tails.
  `ChaCha20Poly1305TailRounds` runs the vector halves, including the SSE4.1
  open's two different scratch saves and the AVX2 open's extra diagonal.

- `ChaCha20Poly1305MainRounds` and `ChaCha20Poly1305AvxRounds` prove one
  fused double round in each main loop. `ChaCha20Poly1305AvxLoops` and
  `ChaCha20Poly1305SealRounds` run the AVX2 inner loops for ten double
  rounds and prove the accumulator is `padBlocks` of the original ciphertext
  prefix modulo `p`. Open hashes 480 bytes before feed-forward. Seal hashes
  416 in the first batch and 480 thereafter. Its loop header splits a
  column round after 41 instructions. The proof joins the two halves across
  the branch and states the invariant at the end of each complete round.

- `ChaCha20Poly1305SseLoops` proves both nested SSE4.1 loops. The inner
  loop runs through zero on its first visit and once on each later visit.
  The outer loop adds a hash on every visit. Ten double rounds hash the
  first seal batch's 192 bytes or a full 256 bytes in open and later seal
  batches.

- `ChaCha20Poly1305SseTail` and `ChaCha20Poly1305OpenTail` prove the
  256-byte SSE4.1 and 512-byte AVX2 open tails up to feed-forward. Both
  hash every whole ciphertext block before XOR, including the blocks
  left after the ten rounds. `ChaCha20Poly1305AvxTail` proves the shared
  AVX2 hash schedules and `ChaCha20Poly1305SealTail` runs the nested
  seal tail loop over 448 or 480 bytes of previous output.

- `ChaCha20Poly1305WideFeed` connects both loop invariants to the
  ChaCha20 rows after ten double rounds. It identifies the common
  feed-forward instructions on each backend. Given the saved rows, the
  additions produce four consecutive blocks on SSE4.1 and eight on AVX2.
  Each group of four packed additions updates two blocks and leaves the
  other groups unchanged.

- `ChaCha20Poly1305Small` proves the six smaller seal tails' nested
  loops, using the same signed count tests as the 512-byte tail. The
  register-only rounds leave the Poly1305 key and ciphertext intact.
  `ChaCha20Poly1305Indexed` runs open's offset loops, including the two
  optional hashes after the 192-byte rounds. `ChaCha20Poly1305Cursor`
  proves the 256- and 384-byte AVX2 open loops, the restoration of the
  input pointer and length, and the last whole-block hashes.

- `ChaCha20Poly1305TailCount` proves the six open hash counts and the
  pointer swaps from the byte length. `ChaCha20Poly1305TailRows` projects
  each live group onto RFC 8439's rows, including the reversed AVX2 sweep.
  `ChaCha20Poly1305TailFeed` adds the saved rows back, reading only the
  counter slots used by that width. `ChaCha20Poly1305SmallLoops` combines
  these results for seal and open. Given the initial rows, saved slots,
  key, masks, accessible input and seal's pending hash count, the loops
  return the accumulator and consecutive keystream blocks ready for XOR.

- `ChaCha20Poly1305TailInit` and `ChaCha20Poly1305TailSave` prove the
  smaller tails' shared vector setup, from the preceding counter or pair
  to the saved rows for every live block. `ChaCha20Poly1305TailStart`
  carries the key, mask and ciphertext reads through those writes.
  `ChaCha20Poly1305SmallPath` composes setup, hashing, rounds and
  feed-forward. It takes the length range, preceding batch's registers,
  readable data, static and disjoint frame slots from dispatch and stops
  before XOR.

- `ChaCha20Poly1305Buffer` tracks the complete in-place XOR prefix and
  untouched input suffix. `ChaCha20Poly1305StreamRows` ties the last
  register group to the RFC 8439 stream, including the AVX2 permutation.
  `ChaCha20Poly1305OpenXor` and `ChaCha20Poly1305OpenLast` run both
  vector loops and AVX2's optional 16-byte store. Given that group,
  the completed prefix, frame and accumulator, `OpenXor.from_rows`
  proves the whole output, tag and restored registers through return.
  `ChaCha20Poly1305BufferFinish` joins the partial block to the completed
  prefix for both directions.

- `ChaCha20Poly1305Batch`, `ChaCha20Poly1305BatchSse`,
  `ChaCha20Poly1305BatchAvx` and `ChaCha20Poly1305BatchGroups`
  prove the earlier full-group stores and preservation of later groups.
  `ChaCha20Poly1305Scratch` carries the original input and caller's
  frame across the counter stores. `ChaCha20Poly1305OpenPath`,
  `ChaCha20Poly1305OpenGroups` and `ChaCha20Poly1305OpenBranch` join
  these proofs to the generated branches. `OpenTail.dispatch` in
  `ChaCha20Poly1305OpenBranches` runs the smaller open tails' unsigned
  comparisons through return, given the preceding batch's counter,
  cursor, authenticated prefix, key and frame, with at most 192 bytes
  left on SSE4.1 or 384 on AVX2.

- `ChaCha20Poly1305SealHash`, `ChaCha20Poly1305SealStore` and
  `ChaCha20Poly1305SealStep` prove one in-place store followed by
  authentication of the newly written ciphertext. `ChaCha20Poly1305Slide`,
  `ChaCha20Poly1305SealXor` and `ChaCha20Poly1305SealLast` run the
  register shifts, vector loop and optional 16-byte AVX2 store.
  `ChaCha20Poly1305Pending` proves that the hash loop closes the gap
  between RDI and RSI. `ChaCha20Poly1305SealGroups` and
  `ChaCha20Poly1305SealPath` join both loops to the stores.
  `Seal.dispatch` in `ChaCha20Poly1305SealBranches` proves the smaller
  seal branches through return given the preceding batch's pending
  ciphertext, registers, key, frame and masks, with the same length
  limits as open.

- `ChaCha20Poly1305TailLayout`, `ChaCha20Poly1305Table` and
  `ChaCha20Poly1305Previous` derive the counter slots, vector loads and
  mask addresses from the caller's regions, the generated static and
  the previous batch's saved rows. `ChaCha20Poly1305TailEntry` uses
  these to supply the smaller tails' setup. `ChaCha20Poly1305Handoff`
  proves seal's pending counts from the pointer updates and the two
  extra AVX2 hashes. `ChaCha20Poly1305OpenExit` runs open's post-batch
  zero test and width comparison through return for the same limits.

- `ChaCha20Poly1305WideOpen` and `ChaCha20Poly1305WideSeal` prove
  the largest tails. `OpenOuter`, `OpenFirst`, `SealFirst`, `SealAvxFirst`
  and `ShortOpen` connect the post-AAD state to the outer loops and tails.
  `Entry.sse` and `Entry.avx` start with the input pointers and lengths.
  They derive the one-time key, run the inlined AAD hash, and prove the
  output and tag through return for every branch, including the short
  paths at 128, 192 and 320 bytes.

- `ChaCha20Poly1305Claim`, `ChaCha20Poly1305Prologue` and
  `ChaCha20Poly1305Abi` establish that starting state. Six pushes and
  the 320-byte reservation leave enough space for every aligned slot.
  The proof reads the key, zero counter and nonce from the caller's
  memory. `ChaCha20Poly1305Correct` proves the in-place RFC 8439 result,
  tag, callee saves and preservation of memory outside the frame and
  output. The public trace stops before the final return stack read.

- `ChaCha20Poly1305Finish` proves the common suffix of all four programs.
  Given the next keystream row, the accumulator for AAD and whole ciphertext
  blocks, the frame contents and memory bounds, `Finish.correct` proves
  the last 0–15 output bytes, the RFC 8439 tag in `rdx ++ rax`, and the
  return to the caller. `ChaCha20Poly1305Partial` runs the byte loops and
  `ChaCha20Poly1305Epilogue` proves the register restores and stack release.

- `Rind/X86_64/ChaCha20Ssse3.lean` proves equal branch and address traces
  for the Linux four-way SSSE3 ChaCha20 routine, including the byte loop
  and REP RET's stack read. The public inputs are the five argument
  registers, stack pointer, and two table addresses. The model uses VG
  loops inside a graph because the first group skips the reload and all
  partial-block paths share a byte loop. `RindIsa/Proven.lean` registers
  the graph for the release-object check and instruction cosimulation.
  The object check covers the 2,516 bytes of code, five relocations, and
  the alignment and used bytes of ZERO and ROT16.

  `ChaCha20Ssse3Core.lean` proves the common path from four initial
  states through the ten double rounds, feed-forward, transpose, and
  length comparison. `ChaCha20Ssse3Bytes.lean` applies
  `ChaCha20Ssse3Tail.lean` to an in-place fragment of 1 to 63 bytes with
  index zero and a disjoint stack block. `ChaCha20Ssse3Proof.lean`
  composes the initial broadcasts, counter reloads, complete-block
  stores and tail setup by induction over the four-block groups. It
  proves the exact RFC 8439 XOR and System V frame through stack
  restoration and supplies an entry witness. `ChaCha20Ssse3Binding.lean`
  binds that theorem and trace to the in-place Rust call. The System V
  rule fixes the graph execution relation and its start label. The
  caller proves the slice fits a Rust object.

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
