# [L] Keccak on the iPads runs as fast as RustCrypto's

## Goal

`sha3-256` and `sha3-512` at 64 B, 1350 B, and 16 KB on the iPad Pro M4 and the iPad mini A17 Pro take no more than 1.10× RustCrypto's time in a Full run, from 1.45× to 1.78× today (steelhead99x/rind#261), and the two-way kernel ML-KEM and ML-DSA batch through gets the same treatment, without slowing Keccak on macOS M4 (`kixtop`), Neoverse, or the Galaxy A16's scalar path.

## Plan

- What runs today: on Apple only, `HaveSha3::check_fast()` sends one-state Keccak to s2n-bignum's `sha3_keccak_f1600_alt` (SHA-3 instructions on lane 0 of each vector) and pairs to `sha3_keccak2_f1600`; elsewhere one state runs the scalar routine. RustCrypto's `keccak` backend uses the same instructions. At 16 KB the M4 spends about 180 ns a permutation against RustCrypto's 125 ns, so the gap is per permutation.
- Start from `benchmarks/ipad-dit-matrix.md`, with its matched controls: DIT slows the SHA-3 instructions only if A against C shows a gap that B against D (scalar) does not, confirmed by timing one `sha3_keccak_f1600_alt` permutation directly with and without DIT; that is an owner trade-off, as for SHA-512, not a kernel fix. B (scalar) faster than A means the iPads should not run `_alt` for one state. `HaveSha3::check_fast()` gates the one-state path and the two- and four-state batches ML-KEM and ML-DSA use, on macOS as well as iOS, so a dispatch change covers only the path the iPads measured (one state, `target_os = "ios"` unless `kixtop` or `mini` measure the same), and a batch or macOS change needs its own measurement there; update the gate's comment, set from Neoverse numbers, with the iPad numbers.
- Otherwise the kernel leads in `benchmarks/ipad-opt-leads.md` section 2, measured one at a time: the double save of `d8`-`d15` (the routines save them and also list `v8`-`v15` as clobbers; confirm in the disassembly), an unrolled round body, a multi-block absorb and squeeze that keeps the state in registers (`rind/src/mid/sha3.rs` `Sponge::absorb`, `SqueezingSponge::squeeze`), the 200-byte state copies in `Sha3Context::finish`, and a two-way permute-and-squeeze that keeps the pair interleaved. The rolled routines are what s2n-bignum proves, and the scalar routine and `mid::sha3`'s sponge are proven on the portable backend (`proofs/Rind/Portable/Keccak.lean`, `KeccakDispatch.lean`), so a changed body imports or plans its proof (an upstream s2n-bignum change, or a Lean proof of rind's), per AGENTS.md.
- Re-run the KATs, the differential tests, ctgrind for SHAKE-based secrets, and the ML-KEM and ML-DSA rows on the iPads, which this changes too.

## Hosts

- macos - builds RindBench (steelhead99x/moq-bench-game's `rindbench/`, with `RIND_DIR` set to the branch) for iOS; the owner runs each A/B on the iPad Pro M4 and the iPad mini A17 Pro

## Required

- [The iPad matrix](/quest/m2/speed/ipad/matrix.md) - whether DIT, the Apple gate, or the harness explains the gap

## Closes

- [#261](https://github.com/steelhead99x/rind/issues/261)
