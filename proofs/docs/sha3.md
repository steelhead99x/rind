# SHA-3 and SHAKE

SHA3-256, SHA3-384, and SHA3-512, and the generic SHAKE sponges ML-KEM and
ML-DSA use, from rind's Rust sponge to s2n-bignum's Keccak-f routines,
OpenSSL's on armv7, or rind's own on the portable backend, in
`Rind/X86_64/Sha3.lean`, which `admin/prove` also writes for aarch64,
armv7 and the portable backend. The four-way
Keccak proof covers the permutation interleaved ML-KEM-768 key generation shares
across its lanes, and `Rind/X86_64/MlKemKeygenRow.lean` (copied to aarch64) how
it schedules the lanes' inputs.

- `sha3_family_digest`: `digest`'s bytes are the hash of the message;
- `sha3_family_context`: a `Context` given the message in any chunks, then
  finished, returns its hash;
- `sha3Family_fips202`: those hashes are FIPS 202's SHA3-256, SHA3-384, and
  SHA3-512;
- `sponge_absorb_spec`, `sponge_finish_spec`, `squeezing_squeeze_spec`: a
  `Sponge` absorbs any message in any pieces, and once finished, each
  `squeeze` writes FIPS 202's sponge on it from the next whole rate block,
  skipping what the last call left of its block, as ML-KEM's J (SHAKE256)
  and its matrix sampling's tail draw;
- `shake128x4_new_spec`, `shake128x4_squeeze_spec`: `SqueezingSponge4xShake128`
  writes the first 504 bytes of SHAKE128 on each of four 34-byte inputs, and
  returns the sponges to squeeze the rest;
- `shake256_batch_spec`: `shake256_batch` writes the first 128 bytes of
  SHAKE256 on each of its 33-byte inputs, up to eight at a time;
- `shake_new_spec`, `shake_read_spec`: a `Shake` reader on a `Sponge` that
  has absorbed a message fills each `read`'s output with the next bytes of
  SHAKE on it, as ML-DSA's H (SHAKE256) and SampleInBall;
- `shake8x_new_spec`, `shake8x_squeeze_spec`: `Shake8x` absorbs one to eight
  inputs shorter than a block, and each `squeeze` writes each lane's next
  whole blocks of SHAKE on its input, as ML-DSA's ExpandA (SHAKE128),
  ExpandS, and ExpandMask (SHAKE256), and ML-KEM-512's noise (SHAKE256).

The sponge is `Rind/Sha3.lean`'s, over bytes, which `sha3_256_eq` and its
siblings, `shake128_eq` and `shake256_eq`, prove FIPS 202's as SymCrypt's
Lean spec (`Rind/SymCrypt/Sha3.lean`, MIT) states it. Keccak-f is
s2n-bignum's `keccak 24` on lanes, the spec its routines' theorems state,
which `Rind/Keccak.lean` proves SymCrypt's KECCAK-f[1600].
`Rind/<Arch>/KeccakDispatch.lean` proves what rind's dispatch to the one-,
two-, four-, and eight-state routines computes, from those theorems and, on
x86_64 with AVX-512, from the proofs of rind's own eight-way Keccak-f, which
`Shake8x` and ML-KEM's samplers run: three assembly blocks of
`low::x86_64::sha3_keccak_lanes`, proven over RindIsa's x86_64 model
(`RindIsa/X86_64/KeccakLanes.lean`). `interleave` and `deinterleave` transpose
the states into rows, word `j` of row `k` being lane `k` of state `j`, and
back (`Rind/X86_64/KeccakWordsProof.lean`, which evaluates each block as moves
of 64-bit words), and `permute8` runs 24 rounds on the rows
(`Rind/X86_64/KeccakLanesProof.lean`, whose round is checked over symbolic
lanes by `decide +kernel`). `Rind/X86_64/KeccakRows.lean` states them on
Rust's arrays. Each
theorem assumes `RunsSha3`: rind's entry guard and CPU checks pass.

The portable backend's Keccak-f, which its SHA-3, ML-KEM, and ML-DSA run, in
`Rind/Portable/Keccak.lean`, over a translation of `low/portable/keccak.rs`
under `--cfg rind_portable`: `keccak_f1600_rc_spec`, `keccak4_f1600_rc_spec`,
and `keccak_nof4_f1600_rc_spec` give each routine over any round constants
that are FIPS 202's, and nothing of the CPU. Each round is `keccak_round`
written out, which `keccak_round_spec` proves by unfolding.
`Rind/Portable/KeccakDispatch.lean` states them as `Rind/<Arch>/KeccakDispatch.lean`
does, over `mid::sha3::RC`, with `generic::keccak8`'s eight states four at a
time, as on aarch64, and assumes `RunsSha3`, the entry guard alone.

On armv7, `hol-light/armv7/keccak_f1600_neon.ml` checks the release bytes of
OpenSSL's NEON permutation and wrapper, proving its 24-round public trace,
literal loads, scratch accesses, lane transfers, and AAPCS save and restore.
`hol-light/armv7/keccak_f1600_int.ml` checks the integer permutation's release
bytes, its 12 round pairs, two stack buffers, loop branch, and return copies.
Both proofs bound their instruction, state, and stack accesses and read the
round constants from the anchored release image. The Lean lane proofs in
`Rind/Armv7/Keccak.lean` cover the interleave and deinterleave arithmetic.
`Rind/Armv7/KeccakDispatch.lean` combines those lemmas with the generated
HOL Light contracts. It proves that both CPU paths permute one state or
the first N of four, preserving the rest. The shared SHA-3 and SHAKE proofs
use these results and the generic eight-state split. Coverage remains
`?` because the AArch32 model is unaudited.
