# Argon2id

Argon2id's shared x86_64 and aarch64 proofs are in `Rind/Argon2/`.
`admin/prove` checks that both targets give the same
extraction of `derive`, `verify`, the streaming hash, scalar permutation and traversal,
byte for byte but for the wrapping of `def` headers, once each target's
kernel and comparison functions take shared names.
`Mixing.lean` proves that the extracted scalar GB (RFC 9106 §3.6) and
BLAKE2b G (RFC 7693 §3.1) perform `MixingSpec.lean`'s eight word updates
for any four in-bounds indices. The BlaMka proof truncates each operand to
32 bits before multiplying and wraps the doubled product and sums at 64 bits.
The 16-word permutation and BLAKE2b round use the same column and diagonal
schedule, with any in-bounds message indices for BLAKE2b.
`Block.lean` applies the permutation to the eight rows and then the eight
columns of word pairs. It proves the scalar G, including both Set and Xor,
against `BlockSpec.lean`. Aeneas translates `compress_block`, including
`xor_blocks` and `permute_block`, and both output loops, `compress_set`
and `compress_xor`. The quote in `Block.lean` covers the dispatch on the
borrowed destination. `FunsExternal.lean` models the quoted `write_word`
as a bounds-checked array update. The Set proof works for arbitrary
initial contents because every word is overwritten before use.

`Rind/Argon2Avx2/` proves the AVX2 instruction lists implement four-lane
BlaMka, the rotations using the linked shuffle masks, and two scalar
permutations per group of rows or columns. `X86_64/Argon2Avx2Correct.lean`
composes the stack, loads, loops, register rounds and stores into a proof
of G for Set and Xor against `BlockSpec.lean`. Both that proof and the
address and branch trace proof in `Argon2Avx2Asm.lean` use the same
`RindIsa` program checked against ELF and Mach-O. The dispatch proof
crosses the existing `sysv_x86_64_call.argon2` boundary. The x86_64 instruction
model remains unaudited.

`Rind/Argon2Avx512/` proves the ZMM instruction lists implement
eight-lane BlaMka with `vprorq` rotations, and four scalar permutations
per group of rows or columns. The `vshufi32x4` half and quarter swaps
gather and scatter each group, and `vpermq` keeps each 256-bit half on
its own line. `X86_64/Argon2Avx512Correct.lean` proves the two
two-iteration loops compute G for Set and Xor. Its unaligned 64-byte
loads, stores and memory-operand xors need no block alignment, and it
reads no static data. The byte check and `Argon2Avx512Asm.lean`'s trace
proof use the same program.

`Rind/Argon2Ssse3/` proves that the eight XMM registers implement one
scalar line, including the two-lane BlaMka and the diagonal shuffles.
`X86_64/Argon2Ssse3Correct.lean` proves the two eight-iteration loops
compute G for Set and Xor. The byte check and `Argon2Ssse3Asm.lean`'s
trace proof use the same program. SSSE3 shares the AVX2 shuffle masks,
public inputs and SysV calling convention. All three x86_64 proofs
share `Argon2/Permutation.lean`'s scalar schedule.

`Rind/Aarch64/Argon2Rounds.lean` proves that each pair of lines computes
two scalar permutations. Baseline NEON overlaps a vector line with a
scalar line. SHA3 uses two vector lines with UMLAL and XAR.
`Argon2Correct.lean` proves G for Set and Xor over the complete program,
including the row and column loops, stack frame and saved registers.
`Argon2Ct.lean` checks the branch and address trace for each program
with public pointers and output mode. The byte checks cover both ELF
and Mach-O. `Argon2Sail.lean` lifts both programs to Arm's Sail model from
their loaded words, with the same result, frame and trace claims. Dispatch
crosses `aapcs64_call.argon2`, which reads those Sail runs. The ArmPilot
slice, the lift and the block specification remain unaudited.

The AVX2 and NEON translations also extract each target's kernel
constructor. `Rind/<Arch>/Argon2.lean` proves that every combination of
feature checks selects a driver that implements G. Each arm of the quoted
dispatch on the borrowed output carries its own proof of Set and Xor.
`admin/prove` supplies the shared translation with a backend parameter
after comparing the two targets. It omits unused discriminant instances
on error enums whose generated names collide with the DER translation.

`Compression.lean` proves BLAKE2b compression against `BlakeSpec.lean`,
including little-endian decoding, all twelve schedules, the 128-bit
byte counter, the last-block flag and feed-forward. `Streaming.lean`
maintains equality with the one-shot hash for every continuation. An
exact fill stays buffered until more input arrives or the hash finishes.
Finalization pads only the last block and truncates to the requested
digest size. `Hash.lean` proves RFC 9106's length prefixes, H′ for short
and long outputs and the conversion from H′ to each 1 KiB seed block.
`HashSpec.lean` specifies these hashes and the H₀ transcript.
`HaclBlakeSpec.lean` proves `BlakeSpec.lean`'s BLAKE2b equal to
`HaclBlake2.lean`'s transliteration of HACL\*'s `Spec.Blake2` at
f557259007db, for every message and digest length up to 64 bytes.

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
Rust. `admin/prove` checks its quote. Prefetch is a no-op. Both addressing and
matrix writes call the selected driver and use its proof of the result.
`fill_seed_spec` proves the first two blocks of every lane equal the specified
seeds. `compress_spec` proves that each write sets the destination in the
first pass and xors into it in later passes, preserving all other blocks.
`Addresses.lean` proves that each independent stream starts with the
pass, lane, slice, rounded block count, pass count and type. It tracks the
counter and both applications of G across the two skipped seeds, every
128-word refresh and each lane in the group. After the first two slices of
pass zero the address comes from the preceding block.

`TraversalSpec.lean` specifies the matrix independently of the extracted
fill. It folds over positions in a legal serial order within each slice,
visiting up to four lanes in lockstep. `visible` hides the uninitialized
part of each lane. `Traversal.lean` proves by induction over the seed,
pass, slice, group, index and lane loops that the visible matrix equals
the specified one and the memory counters match the initialized prefixes.
Every compression reads two set blocks, both distinct from its destination.
Each prefetch uses the same reference calculation. `traversal_spec` starts
from every cost `Params::new` accepts and the zero counters of a successful
allocation, and ends with every block set and its contents specified.
`params_new_legal` and `recommended_legal` cover the constructor and both
recommended costs.

`Final.lean` proves the xor of all last-column blocks and its little-endian
serialization. `Derive.lean` proves the geometry from the requested cost
and relates derive and verify to `tag`, which uses H₀ with the requested
memory cost, the rounded matrix, the final xor and H′. Both public routines
use empty secret and associated data. The proofs include wrong lengths and
refused allocations, with unchanged output on derive failure. Verify refuses
a stored key shorter than 16 bytes before it reserves one, where derive takes
RFC 9106's 4 bytes. It calls the wipe even when matrix allocation fails after
reserving the key.
`Backend.lean` specializes both contracts to `blockG`. The target proofs
require a legal cost and room for twice the requested block count in
the modeled `usize` range. The start and offset of a reference are
each below the rounded lane length, so their sum fits before it wraps.
Every 32-bit memory cost meets this bound on both 64-bit targets.
Derivation uses only
Lean's standard axioms. Verification reuses the `CtEqual.lean` proof over
this translation and the two generated assembly comparison contracts on
each target. `Wipe.lean` models the quoted vector, eight-byte and single-byte
stores and proves that either vector width zeroes the full scratch slice.
Both paths use unsigned comparisons against the remaining length.
This functional model does not cover physical memory effects or Rust
destructors. The heap wipe tests check the allocations at deallocation.

`SpecTest.lean` checks the complete tag with scalar G against RFC 9106
§5.3 and a five-lane OpenSSL vector with a partial group and rounded memory.
`mid::argon2::tests::reference_area_matches_rfc9106` checks the Rust selection
against independently enumerated reference areas and simulates the prefix
lengths on small legal matrices. The Argon2id known-answer tests exercise the
Rust traversal and memory wrapper together.
