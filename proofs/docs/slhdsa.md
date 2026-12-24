# SLH-DSA

SLH-DSA's SHA2 sets use two multi-way SHA-256 compression kernels. Each
theorem gives FIPS 180-4's `rind.spec.sha256.compress` independently for
every 64-byte input block and its eight chaining words.

- `Rind/Aarch64/Sha256x4Asm.lean` proves the naked four-lane routine
  computes four independent `s2n.hashBlocks` results. The lane proof
  composes across the four register sets, then across rounds and blocks.
  Inputs may alias one another, including the duplicated final lane.
  The proof covers the public trace and the 64-byte frame that saves
  D8–D15. `admin/prove lean` compares the instructions, relocations and
  shared K256 table with the release build and generates the contract
  for `compress_x4` from the theorem's lift to Arm's Sail model in
  `Rind/Aarch64/Sha256Sail.lean`.
- `Rind/X86_64/Sha256x8Proof.lean` proves, over RindIsa's unaudited x86_64
  model, the inline assembly of `sha256x8::compress`, registered in
  `RindIsa.Proven` as `RindIsa/X86_64/Sha256x8.lean`. The block byte-swaps
  and transposes the eight blocks and chaining values into 2304 aligned
  bytes below RSP, runs 48 rounds that expand the schedule sixteen words
  ahead and 16 that only consume it, adds the chaining values, and
  transposes them back. It writes only the chaining values and the stack
  below RSP, restores RSP, and leaks only its pointers (`Sha256x8Ct.lean`).
  `Sha256x8Round.lean` checks one round of each loop by evaluating an
  abstract interpreter (`Sha256x8Sim.lean`, proven sound) by
  `decide +kernel`, and `Sha256x8Loop.lean` runs those rounds through the
  block's two loops. `admin/assembly-wrapper-bindings` describes the call from
  the Rust operands, under `SysV.lean`'s rule, and `Sha256x8Bridge.lean`
  carries `compress_correct` to it through `sysv_x86_64_call.sha256x8`.
  `SlhDsaGlueSpec.lean` discharges its table hypothesis from the translated
  `TABLE`.

`Rind/<Arch>/Axioms.lean` pins each theorem's axioms.
The padding and the callers that select and group lanes are SLH-DSA's
multilane glue, which the SLH-DSA proofs below cover.

SLH-DSA's SHAKE sets hash many inputs of under a rate at once, each given in
parts. `Rind/X86_64/Shake4xAvx2.lean` proves rind's four-way AVX2 SHAKE256,
`low::x86_64::sha3_keccak4x_avx2::shake256`, its AVX-512 VL counterpart, and
`Rind/X86_64/Shake8Avx512.lean` its eight-way one-block SHAKE256,
`sha3_keccak8_f1600::shake256`, around the eight-way permutation above:

- `keccak4x.shake256_spec`, `keccak4x.shake256_vl_spec`, `keccak8.shake256_spec`:
  given parts that agree in length across the inputs, whole 8-byte words,
  under SHAKE256's 136-byte rate in all, each output is the first 32 bytes of
  SHAKE256 on its input's parts in turn.

`absorb` and `part` write one word per input into each row before padding
(`load_spec`). With AVX2 the 24 rounds are the inline assembly of
`sha3_keccak4x_avx2::permute`, registered in `RindIsa.Proven` as
`RindIsa/X86_64/KeccakPermute.lean`. `KeccakPermuteProof.lean` proves, over
RindIsa's x86_64 model, that the block leaves in the first five vectors the
first row of each state's lanes permuted by FIPS 202's Keccak-f[1600] (all
the digests read), writes only the vectors and the 832 bytes below RSP,
restores RSP, and leaks only its pointers (`KeccakPermuteCt.lean`):

- `KeccakPermuteRound.lean` checks one round by evaluating an abstract
  interpreter (`KeccakPermuteSim.lean`, proven sound) over symbolic lanes, by
  `decide +kernel`, and `nextT_eval` equates its result with `keccakRound`.
- `KeccakPermuteLoop.lean` runs that round 24 times through the block's loop,
  each round reading the buffer the previous one wrote, with RAX counting
  down and RDX stepping through the round constants.

The AVX-512 rounds, `permute4` and `absorb8`, which reads and writes only the
rows the hash needs, share `permute8`'s round and proof
(`KeccakLanesProof.lean`). `digests4` and `digests8` transpose the first four
rows into consecutive 32-byte digests (`KeccakWordsProof.lean`). Each block
preserves other memory and every register its Rust wrapper does not declare
clobbered, and leaks only its pointers.

`admin/assembly-wrapper-bindings` describes each block's call from its Rust
operands, under `SysV.lean`'s rule. `KeccakLanesBridge.lean` proves that each
description meets the entry conditions above and that its result is the
permuted or moved rows, and `KeccakRows.lean` states that of the opaque Rust
functions through `sysv_x86_64_call.keccak`. `Shake4xAvx2.lean` discharges the
table hypothesis from the translated `CONSTANTS`.
No theorem assumes `RunsSha3`: the kernels' callers
pick them by CPU feature.

SLH-DSA is proven against `Rind/SlhDsa.lean`'s transliteration of FIPS 205
for every parameter set of its table 2 (`P ∈ all`): the SHA2 and SHAKE sets
at each security category, small and fast. Each proof is written once, in the
`Rind/X86_64/SlhDsa*.lean` files below. `admin/prove` replays them over
separate SLH-DSA translations for aarch64, armv7 and 64-bit portable. The dispatch
proofs include x86_64 without AVX2 and aarch64 without crypto instructions.
Portable shares aarch64's serial SHA-256 loop and inactive SHAKE kernels,
using portable Keccak-f for full and partial groups of four states.
armv7 runs the portable backend's SLH-DSA Rust over its own SHA-256, SHA-512
and Keccak-f, so its copies share that serial glue. Its SHA-2 contracts take
each slice under 2^32 bytes, armv7's address space, which the `armv7:`
markers in the shared files prove for every internal buffer and the API
theorems assume of the message. Each
target's `Axioms.lean` pins verification's panic freedom and the following
signature API theorems:

- `api_verify_spec` (`SlhDsaApi.lean`): `rind::slh_dsa::PublicKey::verify` is
  `slh_verify` (algorithm 24), over `verify_spec`:
  `mid::slhdsa::verify` is `slh_verify_internal` (algorithm 20) of the prefix
  and message. The API refuses a context over 255 bytes, and the mid layer
  refuses a public key or signature of another length.
- `api_sign_spec` (`SlhDsaSign.lean`): `KeyPair::sign` is the hedged
  `slh_sign` (algorithm 22) with `addrnd` the `n` bytes the system random
  source draws. It refuses a context over 255 bytes or a failed draw, over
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
impl is its byte array's (`IsBytes`). Aeneas translates
`mid::sha3::shake256_xn`, including the batch eligibility test, lane
selection and four-state fallback.
`SlhDsaShake.lean` proves absorption, padding, permutation and output stores
over that fallback. Aeneas translates the four- and eight-lane batch
adapters too, and `SlhDsaLanes.lean` proves both paths. The in-place path,
which a full batch of 32-byte outputs takes, flattens the outputs and
rechunks them by 32. `SlhDsaShake.lean`'s `in_place_views` proves that
writing the kernel's lanes back through those views writes the first
outputs, as the copying path does.
Aeneas translates the four- and eight-lane entry points and the check
for eight-lane support into each target's `SlhDsa/Kernels.lean`.
`SlhDsaGlue.lean` proves that dispatch selects the verified kernels
on x86_64 and declines both widths on AArch64, armv7 and portable.
`admin/prove` checks the x86_64 pointer operations against their Rust quotes.
Aeneas translates the eight-way SHA-256 finish too: its serial loop, the
x86_64 AVX2 path down to `compress`'s generated theorem, and the AArch64
four-lane path down to `compress_x4`'s generated contract.
`SlhDsaGlueSpec.lean` proves each against `sha256Finished`, and its `Glue`
holds only that x86_64's SHA extensions check returns. `SlhDsaLanes.lean`
proves that the SHAKE dispatch hashes each lane under `PartsAgree`, which
its caller establishes, and that `Hasher::thash` is `F`, `H`, and `T_l`
of each lane. The random draws are
hypotheses, outside the functional spec. A message is within the SHA-2
proofs' `maxInput`, less the bytes `H_msg`, HMAC, and the API's prefix add.

## Foundations

`benchmarks/verified.toml` registers key generation, signing and verification
as `assumed` on x86_64, aarch64, armv7 and the portable backend. On every
backend, `Rind.SlhDsa`, rind's own FIPS 205 spec, holds them short of a ✓: no
audited FIPS 205 spec exists to prove it equal to
([spec grounding](/quest/m2/tcb/spec-grounding/slh-dsa.md)). armv7 also rests
on the AArch32 model, which rind wrote, under the HOL Light proofs of its
SHA-256, SHA-512 and Keccak-f in `Rind/Armv7/Generated/HolLight.lean`.
