// Written for Graviola by Joe Birr-Pixton, 2026.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The SHA3 hash function and SHAKE construction.
//!
//! See <https://nvlpubs.nist.gov/nistpubs/fips/nist.fips.202.pdf>

#[cfg(any(feature = "slh-dsa", rind_backend = "x86_64", rind_backend = "aarch64"))]
use crate::low::sha3_keccak_nof4_f1600;
#[cfg(feature = "slh-dsa")]
use crate::low::sha3_keccak4_f1600;
use crate::low::{Entry, sha3_keccak_f1600, sha3_keccak_nof8_f1600};

/// A context for incremental computation of a SHA3 hash with an `R`-byte
/// rate and an `OUT`-byte digest.
#[derive(Clone, Copy)]
pub(crate) struct Sha3Context<const R: usize, const OUT: usize> {
    sponge: Sponge<R, SHA_PAD_BYTE>,
}

impl<const R: usize, const OUT: usize> Sha3Context<R, OUT> {
    /// Start a new hash computation.
    pub(crate) const fn new() -> Self {
        // FIPS 202 gives SHA3 a capacity of twice its digest length.
        const { assert!(R == 200 - 2 * OUT) };
        Self {
            sponge: Sponge::new(),
        }
    }

    /// Add `bytes` to the ongoing hash computation.
    pub(crate) fn update(&mut self, bytes: &[u8]) {
        self.sponge.absorb(bytes);
    }

    /// Complete the computation, returning the hash output.
    pub(crate) fn finish(&self) -> [u8; OUT] {
        let mut digest = [0u8; OUT];
        SqueezingSponge::<R>::new(self.sponge.padded_state()).squeeze(&mut digest);
        digest
    }

    /// The output size of this hash.
    pub(crate) const OUTPUT_SZ: usize = OUT;
}

/// SHA3-256.
pub(crate) type Sha3_256Context = Sha3Context<{ (1600 - 512) / 8 }, 32>;

/// SHA3-384.
pub(crate) type Sha3_384Context = Sha3Context<{ (1600 - 768) / 8 }, 48>;

/// SHA3-512.
pub(crate) type Sha3_512Context = Sha3Context<{ (1600 - 1024) / 8 }, 64>;

pub(crate) type Shake128Sponge = Sponge<SHAKE_128_R_BYTES, SHAKE_PAD_BYTE>;
pub(crate) type Shake128SqueezingSponge = SqueezingSponge<SHAKE_128_R_BYTES>;
pub(crate) type Shake256Sponge = Sponge<SHAKE_256_R_BYTES, SHAKE_PAD_BYTE>;

/// SHAKE with rate `R`, read incrementally from a sponge that has absorbed
/// its input.
///
/// ML-KEM squeezes the sponges directly; ML-DSA reads through this.
#[cfg(any(feature = "ml-dsa", test))]
pub(crate) struct Shake<const R: usize> {
    sponge: SqueezingSponge<R>,
    buffer: [u8; R],
    /// How much of `buffer` has been read: all of it until a read squeezes
    /// into it.
    buffer_offset: usize,
}

/// SHAKE128's reader, which only the tests use.
#[cfg(test)]
pub(crate) type Shake128 = Shake<SHAKE_128_R_BYTES>;

/// SHAKE256's reader.
#[cfg(feature = "ml-dsa")]
pub(crate) type Shake256 = Shake<SHAKE_256_R_BYTES>;

#[cfg(any(feature = "ml-dsa", test))]
impl<const R: usize> Shake<R> {
    /// Pads what `sponge` has absorbed, to read its output.
    pub(crate) fn new(sponge: &Sponge<R, SHAKE_PAD_BYTE>) -> Self {
        Self {
            sponge: sponge.finish(),
            buffer: [0; R],
            buffer_offset: R,
        }
    }

    /// Fills `output` with the next bytes of output.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "buffer_offset <= R, held <= min(R - buffer_offset, len) and held <= whole <= len, so every difference and range is in bounds"
    )]
    pub(crate) fn read(&mut self, output: &mut [u8]) {
        let len = output.len();
        let held = Ord::min(R - self.buffer_offset, len);
        output[..held].copy_from_slice(&self.buffer[self.buffer_offset..self.buffer_offset + held]);
        self.buffer_offset += held;
        if held == len {
            return;
        }

        // The buffer is spent: squeeze whole blocks straight into `output`,
        // and the last partial one through the buffer.
        let whole = held + (len - held) / R * R;
        self.sponge.squeeze(&mut output[held..whole]);
        if whole < len {
            self.sponge.squeeze(&mut self.buffer);
            output[whole..].copy_from_slice(&self.buffer[..len - whole]);
            self.buffer_offset = len - whole;
        }
    }
}

/// Computes `P` 128-byte SHAKE256 outputs in one go, eight at a time.
///
/// Each item of `inputs` shall be 40 bytes in length, which accommodates ML-KEM's `SamplePolyCBD`
/// requirements of 33 bytes.  The 34th byte shall be `SHAKE_PAD_BYTE` and the remainder shall be
/// zeroes.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "j < n = min(P - done, 8) and done advances by n up to P, so done + j < P and j < 8"
)]
pub(crate) fn shake256_batch<const P: usize>(inputs: &[[u8; 40]; P], outputs: &mut [[u8; 128]; P]) {
    let mut states = [[0; 25]; 8];
    let mut done = 0;
    while done < P {
        let n = Ord::min(P - done, 8);
        for j in 0..n {
            debug_assert!(inputs[done + j][33] == SHAKE_PAD_BYTE);
            states[j] = padded_block::<SHAKE_256_R_BYTES>(&inputs[done + j]);
        }

        // A short batch leaves stale states in the unused lanes, whose
        // outputs are never read.
        sha3_keccak_nof8_f1600(&mut states, n, &RC);

        for j in 0..n {
            store_bytes(&states[j], &mut outputs[done + j]);
        }
        done += n;
    }
}

/// A sponge that has absorbed its input and owes a Keccak-f before each
/// output block, so a read never permutes for output it doesn't use.
pub(crate) struct SqueezingSponge<const R: usize> {
    s: [u64; 25],
}

impl<const R: usize> SqueezingSponge<R> {
    /// Resume squeezing from state `s`, which owes a Keccak-f.
    pub(crate) fn new(s: [u64; 25]) -> Self {
        Self { s }
    }

    /// Squeeze into `output`.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "done < output.len() and n <= output.len() - done, so done + n <= output.len()"
    )]
    pub(crate) fn squeeze(&mut self, output: &mut [u8]) {
        Entry::assert_held();
        let mut done = 0;
        while done < output.len() {
            let n = Ord::min(R, output.len() - done);
            sha3_keccak_f1600(&mut self.s, &RC);
            store_bytes(&self.s, &mut output[done..done + n]);
            done += n;
        }
    }
}

/// Four SHAKE128 sponges squeezed in step.
pub(crate) struct SqueezingSponge4xShake128 {
    /// The four sponges' states, then four unused ones: the eight-way
    /// Keccak-f, which on AVX-512 costs less than the four-way one, permutes
    /// them in place.
    states: [[u64; 25]; 8],
}

impl SqueezingSponge4xShake128 {
    /// Makes four new `SqueezingSponge`s by processing four SHAKE128 inputs.
    ///
    /// Each item of `input` shall be 40 bytes in length, which matches ML-KEM's requirements
    /// of 34 bytes.  The 35th byte shall be `SHAKE_PAD_BYTE` and the remainder shall be zeroes.
    #[expect(
        clippy::indexing_slicing,
        reason = "j < 4, inside both arrays, and byte 34 is inside each 40-byte input"
    )]
    pub(crate) fn new(inputs: &[[u8; 40]; 4]) -> Self {
        let mut states = [[0; 25]; 8];
        for j in 0..4 {
            debug_assert!(inputs[j][34] == SHAKE_PAD_BYTE);
            states[j] = padded_block::<SHAKE_128_R_BYTES>(&inputs[j]);
        }
        sha3_keccak_nof8_f1600(&mut states, 4, &RC);

        Self { states }
    }

    /// Squeezes three blocks of each sponge into `output`, returning the
    /// sponges, which then owe a Keccak-f as a `SqueezingSponge` expects.
    #[allow(
        clippy::needless_range_loop,
        reason = "indexed rather than zipped, which Aeneas cannot translate"
    )]
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "block < 3 and j < 4, so start + SHAKE_128_R_BYTES <= 3 * SHAKE_128_R_BYTES, the row length"
    )]
    pub(crate) fn squeeze(
        mut self,
        output: &mut [[u8; SHAKE_128_R_BYTES * 3]; 4],
    ) -> [SqueezingSponge<SHAKE_128_R_BYTES>; 4] {
        // The states are post-absorb, so: squeeze, Keccak-f, squeeze,
        // Keccak-f, squeeze.
        for block in 0..3 {
            if block > 0 {
                sha3_keccak_nof8_f1600(&mut self.states, 4, &RC);
            }
            for j in 0..4 {
                let start = block * SHAKE_128_R_BYTES;
                store_bytes(
                    &self.states[j],
                    &mut output[j][start..start + SHAKE_128_R_BYTES],
                );
            }
        }

        let s = self.states;
        [s[0], s[1], s[2], s[3]].map(SqueezingSponge::new)
    }
}

/// Squeezes three blocks per sponge of eight SHAKE128 inputs, returning the
/// sponges, which then owe a Keccak-f as a `SqueezingSponge` expects.
#[cfg(rind_backend = "x86_64")]
#[allow(
    clippy::needless_range_loop,
    reason = "indexed rather than zipped, which Aeneas cannot translate"
)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "block < 3 and j < 8, so start + SHAKE_128_R_BYTES <= 3 * SHAKE_128_R_BYTES, and byte 34 is inside each 40-byte input"
)]
pub(crate) fn shake128_8x_squeeze(
    inputs: &[[u8; 40]; 8],
    output: &mut [[u8; SHAKE_128_R_BYTES * 3]; 8],
) -> [Shake128SqueezingSponge; 8] {
    let mut states = [[0; 25]; 8];
    for j in 0..8 {
        debug_assert!(inputs[j][34] == SHAKE_PAD_BYTE);
        states[j] = padded_block::<SHAKE_128_R_BYTES>(&inputs[j]);
    }
    for block in 0..3 {
        sha3_keccak_nof8_f1600(&mut states, 8, &RC);
        for j in 0..8 {
            let start = block * SHAKE_128_R_BYTES;
            store_bytes(&states[j], &mut output[j][start..start + SHAKE_128_R_BYTES]);
        }
    }
    [
        SqueezingSponge::new(states[0]),
        SqueezingSponge::new(states[1]),
        SqueezingSponge::new(states[2]),
        SqueezingSponge::new(states[3]),
        SqueezingSponge::new(states[4]),
        SqueezingSponge::new(states[5]),
        SqueezingSponge::new(states[6]),
        SqueezingSponge::new(states[7]),
    ]
}

/// Squeeze three blocks per sponge of a row of the ML-KEM-768 matrix,
/// sharing their first two permutations with keygen's two remaining
/// SHAKE256 noise samples of `seed`, with nonces 0 and 1, into `samples`.
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[allow(
    clippy::needless_range_loop,
    reason = "indexed rather than zipped, which Aeneas cannot translate"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "nonce < 2, the length of samples, and the seed fills the first 32 of the input's 40 bytes"
)]
pub(crate) fn shake128_keygen_row_noise(
    inputs: &[[u8; 40]; 3],
    seed: &[u8; 32],
    samples: &mut [[u8; 128]; 2],
    output: &mut [[u8; SHAKE_128_R_BYTES * 3]; 3],
) -> [Shake128SqueezingSponge; 3] {
    let mut states = keygen_row_states(inputs, [0; 25]);
    for nonce in 0..2 {
        let mut input = [0; 40];
        input[..32].copy_from_slice(seed);
        input[32] = nonce as u8;
        input[33] = SHAKE_PAD_BYTE;
        states[3] = padded_block::<SHAKE_256_R_BYTES>(&input);
        keygen_row_block(&mut states, nonce, output);
        store_bytes(&states[3], &mut samples[nonce]);
    }
    keygen_row_block(&mut states, 2, output);
    [states[0], states[1], states[2]].map(SqueezingSponge::new)
}

/// Squeeze three blocks per sponge of a row of the ML-KEM-768 matrix,
/// sharing their permutations with `hash`, which absorbs `blocks`, up to
/// three complete SHA3-256 blocks, from a block boundary.
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "block < 3, and block < blocks.len() where it indexes blocks"
)]
pub(crate) fn shake128_keygen_row_hash(
    inputs: &[[u8; 40]; 3],
    hash: &mut Sha3_256Context,
    blocks: &[[u8; SHAKE_256_R_BYTES]],
    output: &mut [[u8; SHAKE_128_R_BYTES * 3]; 3],
) -> [Shake128SqueezingSponge; 3] {
    debug_assert!(hash.sponge.used == 0 && blocks.len() <= 3);
    let mut states = keygen_row_states(inputs, hash.sponge.s);
    for block in 0..3 {
        if block < blocks.len() {
            add_bytes(&mut states[3], 0, &blocks[block]);
        }
        keygen_row_block(&mut states, block, output);
        if block + 1 == blocks.len() {
            hash.sponge.s = states[3];
        }
    }
    [states[0], states[1], states[2]].map(SqueezingSponge::new)
}

/// The three SHAKE128 sponges of a matrix row, absorbed and owing a
/// Keccak-f, then the fourth lane `lane`.
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
fn keygen_row_states(inputs: &[[u8; 40]; 3], lane: [u64; 25]) -> [[u64; 25]; 4] {
    [
        padded_block::<SHAKE_128_R_BYTES>(&inputs[0]),
        padded_block::<SHAKE_128_R_BYTES>(&inputs[1]),
        padded_block::<SHAKE_128_R_BYTES>(&inputs[2]),
        lane,
    ]
}

/// Permutes the four states, then stores output block `block`, below 3, of
/// each of the first three.
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "block and col are below 3, and each output holds three full SHAKE128 blocks"
)]
fn keygen_row_block(
    states: &mut [[u64; 25]; 4],
    block: usize,
    output: &mut [[u8; SHAKE_128_R_BYTES * 3]; 3],
) {
    sha3_keccak_nof4_f1600::<4>(states, &RC);
    let start = block * SHAKE_128_R_BYTES;
    for col in 0..3 {
        store_bytes(
            &states[col],
            &mut output[col][start..start + SHAKE_128_R_BYTES],
        );
    }
}

/// Up to eight SHAKE instances with rate `R`, each over an input shorter
/// than one block, squeezed in step so their permutations run together.
pub(crate) struct Shake8x<const R: usize> {
    states: [[u64; 25]; 8],
    /// How many of `states` are in use, from one to eight.
    lanes: usize,
}

/// Eight SHAKE128 instances in step, as ML-DSA expands its matrix.
#[cfg(any(feature = "ml-dsa", test))]
pub(crate) type Shake128x8 = Shake8x<SHAKE_128_R_BYTES>;

/// Eight SHAKE256 instances in step.
pub(crate) type Shake256x8 = Shake8x<SHAKE_256_R_BYTES>;

impl<const R: usize> Shake8x<R> {
    /// Absorbs each of `inputs`, one to eight of them, into its own instance.
    #[allow(
        clippy::needless_range_loop,
        reason = "indexed rather than zipped, which Aeneas cannot translate"
    )]
    #[expect(
        clippy::indexing_slicing,
        reason = "j < lanes, which the assert bounds by 8, the length of states, and lanes = inputs.len()"
    )]
    pub(crate) fn new<const LEN: usize>(inputs: &[[u8; LEN]]) -> Self {
        const { assert!(LEN < R) };
        let lanes = inputs.len();
        assert!(lanes != 0 && lanes <= 8);
        let mut states = [[0; 25]; 8];
        for j in 0..lanes {
            add_bytes(&mut states[j], 0, &inputs[j]);
            pad::<R, SHAKE_PAD_BYTE>(&mut states[j], LEN);
        }
        Self { states, lanes }
    }

    /// Squeezes the next `N` bytes of each instance into its item of
    /// `outputs`, a whole number of blocks. The items for lanes not in use
    /// are left unchanged.
    #[allow(
        clippy::needless_range_loop,
        reason = "indexed rather than zipped, which Aeneas cannot translate"
    )]
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "R is a nonzero rate, block < N / R so (block + 1) * R <= N, and j < lanes <= 8"
    )]
    pub(crate) fn squeeze<const N: usize>(&mut self, outputs: &mut [[u8; N]; 8]) {
        const { assert!(N.is_multiple_of(R)) };
        Entry::assert_held();
        for block in 0..N / R {
            // The lanes not in use hold stale states, whose outputs are
            // never written.
            sha3_keccak_nof8_f1600(&mut self.states, self.lanes, &RC);
            for j in 0..self.lanes {
                store_bytes(&self.states[j], &mut outputs[j][block * R..(block + 1) * R]);
            }
        }
    }
}

/// SHAKE256 of each of `inputs`, one to eight, writing the first `OUT` bytes
/// of each, at most a block, to its item of `outputs`.
/// Items of `outputs` past the inputs stay as they were.
/// Each input is its `P` parts in turn, and the inputs' parts agree in
/// length, so they absorb in place, without being copied together.
///
/// SLH-DSA hashes this way; unlike `Shake8x`, an input may span blocks.
#[cfg(feature = "slh-dsa")]
pub(crate) fn shake256_xn<const OUT: usize, const P: usize>(
    inputs: &[[&[u8]; P]],
    outputs: &mut [[u8; OUT]],
) {
    const { assert!(OUT <= SHAKE_256_R_BYTES) };
    let lanes = inputs.len();
    assert!(lanes != 0 && lanes <= 8 && outputs.len() >= lanes);
    Entry::assert_held();

    if !try_batch(inputs, outputs) {
        by_fours(inputs, outputs);
    }
}

#[cfg(feature = "slh-dsa")]
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    reason = "shake256_xn checks that inputs is nonempty"
)]
fn try_batch<const OUT: usize, const P: usize>(
    inputs: &[[&[u8]; P]],
    outputs: &mut [[u8; OUT]],
) -> bool {
    let lanes = inputs.len();
    // Inputs under a block, of whole words, which every F, H, and PRF of
    // SLH-DSA is, three or more at once: each lane's words go into the
    // vectors and its digest out of them in registers, eight at once where
    // the CPU permutes eight. A short batch repeats its last lane. Lengths
    // are public.
    if OUT <= 32 && lanes >= 3 && fits_batch(&inputs[0], 0, SHAKE_256_R_BYTES) {
        if lanes > 4 {
            batch8(inputs, outputs)
        } else {
            batch4(inputs, outputs)
        }
    } else {
        false
    }
}

// Aeneas can translate recursion over borrowed parts but cannot join the
// borrows at a loop back edge. SLH-DSA supplies just three parts per lane.
#[cfg(feature = "slh-dsa")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::manual_is_multiple_of,
    reason = "part < P, len < room before subtraction, and Aeneas models remainder directly"
)]
fn fits_batch<const P: usize>(input: &[&[u8]; P], part: usize, room: usize) -> bool {
    if part == P {
        return true;
    }
    let len = input[part].len();
    len < room && len % 8 == 0 && fits_batch(input, part + 1, room - len)
}

// Full batches of 32-byte outputs go straight to the caller's buffer to
// avoid reading back vector stores in smaller pieces. For short batches,
// repeat the last input, then copy only the active digests. Direct calls
// keep both paths visible to Aeneas, which cannot translate a kernel pointer.
#[cfg(feature = "slh-dsa")]
#[inline]
fn batch4_in_place<const P: usize, const OUT: usize>(
    inputs: &[[&[u8]; P]],
    outputs: &mut [[u8; OUT]],
) -> Option<bool> {
    if OUT == 32
        && let Ok(full) = inputs.try_into()
        && let Some(out) = outputs
            .as_flattened_mut()
            .as_chunks_mut::<32>()
            .0
            .first_chunk_mut::<4>()
    {
        Some(crate::low::sha3_keccak4x_shake256(full, out))
    } else {
        None
    }
}

#[cfg(feature = "slh-dsa")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "shake256_xn checks lanes > 0, and each index is at most lanes - 1"
)]
fn batch4<const OUT: usize, const P: usize>(
    inputs: &[[&[u8]; P]],
    outputs: &mut [[u8; OUT]],
) -> bool {
    let lanes = inputs.len();
    if let Some(done) = batch4_in_place(inputs, outputs) {
        return done;
    }
    let full = [
        inputs[Ord::min(0, lanes - 1)],
        inputs[Ord::min(1, lanes - 1)],
        inputs[Ord::min(2, lanes - 1)],
        inputs[Ord::min(3, lanes - 1)],
    ];
    let mut digests = [[0u8; 32]; 4];
    let done = crate::low::sha3_keccak4x_shake256(&full, &mut digests);
    if done {
        copy_batch(outputs, &digests, lanes);
    }
    done
}

#[cfg(feature = "slh-dsa")]
#[inline]
fn batch8_in_place<const P: usize, const OUT: usize>(
    inputs: &[[&[u8]; P]],
    outputs: &mut [[u8; OUT]],
) -> Option<bool> {
    if OUT == 32
        && let Ok(full) = inputs.try_into()
        && let Some(out) = outputs
            .as_flattened_mut()
            .as_chunks_mut::<32>()
            .0
            .first_chunk_mut::<8>()
    {
        Some(crate::low::sha3_keccak8x_shake256(full, out))
    } else {
        None
    }
}

#[cfg(feature = "slh-dsa")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "shake256_xn checks lanes > 0, and each index is at most lanes - 1"
)]
fn batch8<const OUT: usize, const P: usize>(
    inputs: &[[&[u8]; P]],
    outputs: &mut [[u8; OUT]],
) -> bool {
    let lanes = inputs.len();
    if let Some(done) = batch8_in_place(inputs, outputs) {
        return done;
    }
    let full = [
        inputs[Ord::min(0, lanes - 1)],
        inputs[Ord::min(1, lanes - 1)],
        inputs[Ord::min(2, lanes - 1)],
        inputs[Ord::min(3, lanes - 1)],
        inputs[Ord::min(4, lanes - 1)],
        inputs[Ord::min(5, lanes - 1)],
        inputs[Ord::min(6, lanes - 1)],
        inputs[Ord::min(7, lanes - 1)],
    ];
    let mut digests = [[0u8; 32]; 8];
    let done = crate::low::sha3_keccak8x_shake256(&full, &mut digests);
    if done {
        copy_batch(outputs, &digests, lanes);
    }
    done
}

#[cfg(feature = "slh-dsa")]
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    reason = "shake256_xn checks that outputs cover all lanes"
)]
fn by_fours<const OUT: usize, const P: usize>(inputs: &[[&[u8]; P]], outputs: &mut [[u8; OUT]]) {
    let lanes = inputs.len();
    if lanes > 4 {
        shake256_x4(&inputs[..4], &mut outputs[..4]);
        shake256_x4(&inputs[4..], &mut outputs[4..lanes]);
    } else {
        shake256_x4(inputs, outputs);
    }
}

/// Copies the first `OUT` bytes of the kernel digests to the active outputs.
#[cfg(feature = "slh-dsa")]
#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "the selected kernel covers all lanes, shake256_xn checks outputs.len(), and try_batch checks OUT <= 32"
)]
fn copy_batch<const L: usize, const OUT: usize>(
    outputs: &mut [[u8; OUT]],
    digests: &[[u8; 32]; L],
    lanes: usize,
) {
    for j in 0..lanes {
        outputs[j].copy_from_slice(&digests[j][..OUT]);
    }
}

/// `shake256_xn` of one to four inputs, a state each.
#[cfg(feature = "slh-dsa")]
fn shake256_x4<const OUT: usize, const P: usize>(inputs: &[[&[u8]; P]], outputs: &mut [[u8; OUT]]) {
    let mut states = [[0u64; 25]; 4];
    let used = absorb_parts(inputs, 0, &mut states, 0);
    finish_x4(inputs.len(), used, &mut states, outputs);
}

#[cfg(feature = "slh-dsa")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "there is at least one input and part < P"
)]
fn absorb_parts<const P: usize>(
    inputs: &[[&[u8]; P]],
    part: usize,
    states: &mut [[u64; 25]; 4],
    used: usize,
) -> usize {
    if part < P {
        let len = inputs[0][part].len();
        let used = absorb_part(inputs, part, 0..len, states, used);
        absorb_parts(inputs, part + 1, states, used)
    } else {
        used
    }
}

#[cfg(feature = "slh-dsa")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    reason = "used < R and take fits both the remaining bytes and the current block"
)]
fn absorb_part<const P: usize>(
    inputs: &[[&[u8]; P]],
    part: usize,
    bytes: core::ops::Range<usize>,
    states: &mut [[u64; 25]; 4],
    used: usize,
) -> usize {
    if bytes.start < bytes.end {
        let take = Ord::min(SHAKE_256_R_BYTES - used, bytes.end - bytes.start);
        let stop = bytes.start + take;
        add_lanes(inputs, part, bytes.start..stop, states, used, 0);
        let used = used + take;
        if used == SHAKE_256_R_BYTES {
            permute_x4(inputs.len(), states);
            absorb_part(inputs, part, stop..bytes.end, states, 0)
        } else {
            absorb_part(inputs, part, stop..bytes.end, states, used)
        }
    } else {
        used
    }
}

#[cfg(feature = "slh-dsa")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "at most four lanes with equally sized parts and bytes bounded by absorb_part"
)]
fn add_lanes<const P: usize>(
    inputs: &[[&[u8]; P]],
    part: usize,
    bytes: core::ops::Range<usize>,
    states: &mut [[u64; 25]; 4],
    used: usize,
    j: usize,
) {
    if j < inputs.len() {
        let input = inputs[j][part];
        debug_assert!(input.len() == inputs[0][part].len());
        let chunk = &input[bytes.start..bytes.end];
        add_bytes(&mut states[j], used, chunk);
        add_lanes(inputs, part, bytes, states, used, j + 1);
    }
}

#[cfg(feature = "slh-dsa")]
#[inline(always)]
fn permute_x4(lanes: usize, states: &mut [[u64; 25]; 4]) {
    match lanes {
        4 => sha3_keccak4_f1600(states, &RC),
        3 => sha3_keccak_nof4_f1600::<3>(states, &RC),
        2 => sha3_keccak_nof4_f1600::<2>(states, &RC),
        _ => sha3_keccak_nof4_f1600::<1>(states, &RC),
    }
}

// Keep the final block independent of the nested input borrows so Aeneas
// can translate the padding, permutation and output loops together.
#[cfg(feature = "slh-dsa")]
#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "shake256_x4 has at most four lanes and at least as many outputs"
)]
fn finish_x4<const OUT: usize>(
    lanes: usize,
    used: usize,
    states: &mut [[u64; 25]; 4],
    outputs: &mut [[u8; OUT]],
) {
    let mut j = 0;
    while j < lanes {
        pad::<SHAKE_256_R_BYTES, SHAKE_PAD_BYTE>(&mut states[j], used);
        j += 1;
    }
    permute_x4(lanes, states);
    let mut j = 0;
    while j < lanes {
        store_bytes(&states[j], &mut outputs[j]);
        j += 1;
    }
}

/// A sponge absorbing input, XORed into the state as it arrives, so it needs
/// no buffer.
#[derive(Clone, Copy)]
pub(crate) struct Sponge<const R: usize, const PAD: u8> {
    s: [u64; 25],
    /// The bytes of the current block absorbed so far, under `R`.
    used: usize,
}

impl<const R: usize, const PAD: u8> Sponge<R, PAD> {
    pub(crate) const fn new() -> Self {
        Self { s: [0; _], used: 0 }
    }

    #[expect(
        clippy::arithmetic_side_effects,
        reason = "used < R, and the first branch only adds a length under R - used"
    )]
    pub(crate) fn absorb(&mut self, bytes: &[u8]) {
        let room = R - self.used;
        if bytes.len() < room {
            add_bytes(&mut self.s, self.used, bytes);
            self.used += bytes.len();
            return;
        }

        // `digest::Context::update` leaves entering to here, so an update
        // that completes no block skips it.
        let _entry = Entry::new_secret();
        let (head, bytes) = bytes.split_at(room);
        add_bytes(&mut self.s, self.used, head);
        sha3_keccak_f1600(&mut self.s, &RC);

        let (blocks, rest) = bytes.as_chunks::<R>();
        for block in blocks {
            add_bytes(&mut self.s, 0, block);
            sha3_keccak_f1600(&mut self.s, &RC);
        }
        add_bytes(&mut self.s, 0, rest);
        self.used = rest.len();
    }

    /// Pads the input absorbed so far, to squeeze the output.
    pub(crate) fn finish(&self) -> SqueezingSponge<R> {
        SqueezingSponge::new(self.padded_state())
    }

    /// The state with the final block's padding added, owing its Keccak-f.
    fn padded_state(&self) -> [u64; 25] {
        let mut s = self.s;
        pad::<R, PAD>(&mut s, self.used);
        s
    }
}

/// Pads input absorbed `used` bytes into the state's block, under the rate
/// `R`: the domain byte `PAD`, then the rate's last bit.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "R is a rate from 8 to 200 bytes, so R / 8 - 1 is a lane of the 25"
)]
fn pad<const R: usize, const PAD: u8>(s: &mut [u64; 25], used: usize) {
    add_bytes(s, used, &[PAD]);
    s[R / 8 - 1] ^= 0x80 << 56;
}

/// XORs `bytes` into the state's little-endian lanes from byte `offset`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "offset + bytes.len() is within the 200-byte state, so every lane index is under 25"
)]
fn add_bytes(s: &mut [u64; 25], offset: usize, bytes: &[u8]) {
    // Up to the next lane boundary, then whole lanes, then the rest.
    let (lane, shift) = (offset / 8, offset % 8);
    let lead = Ord::min((8 - shift) % 8, bytes.len());
    let (head, bytes) = bytes.split_at(lead);
    if !head.is_empty() {
        s[lane] ^= partial_lane(head) << (8 * shift);
    }

    let first = offset.div_ceil(8);
    let (lanes, tail) = bytes.as_chunks::<8>();
    let whole = &mut s[first..first + lanes.len()];
    for (i, lane) in lanes.iter().enumerate() {
        whole[i] ^= u64::from_le_bytes(*lane);
    }
    if !tail.is_empty() {
        s[first + lanes.len()] ^= partial_lane(tail);
    }
}

/// The state absorbing the one block `input`: a message, its first padding
/// byte, then zeroes, under the rate `R`, whose last bit then ends the padding.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "R is a rate from 8 to 200 bytes, so R / 8 - 1 is a lane of the 25"
)]
fn padded_block<const R: usize>(input: &[u8; 40]) -> [u64; 25] {
    let mut s = [0; 25];
    add_bytes(&mut s, 0, input);
    s[R / 8 - 1] ^= 0x80 << 56;
    s
}

/// Writes the state's first `output.len()` bytes, under the rate, into
/// `output`: its lanes little-endian.
// Inlined so that a squeeze of whole blocks stores them as vectors.
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    reason = "output.len() is at most the rate, under 200 bytes, so lanes.len() < 25 and i < lanes.len()"
)]
fn store_bytes(s: &[u64; 25], output: &mut [u8]) {
    let (lanes, tail) = output.as_chunks_mut::<8>();
    let whole = &s[..lanes.len()];
    #[allow(
        clippy::needless_range_loop,
        reason = "indexed, since Aeneas cannot translate `iter_mut`"
    )]
    for i in 0..lanes.len() {
        lanes[i] = whole[i].to_le_bytes();
    }
    if !tail.is_empty() {
        let n = tail.len();
        tail.copy_from_slice(&s[lanes.len()].to_le_bytes()[..n]);
    }
}

/// `bytes`, under eight, as the low bytes of a little-endian lane.
#[expect(clippy::indexing_slicing, reason = "callers pass under 8 bytes")]
fn partial_lane(bytes: &[u8]) -> u64 {
    let mut lane = [0u8; 8];
    lane[..bytes.len()].copy_from_slice(bytes);
    u64::from_le_bytes(lane)
}

pub(crate) const RC: [u64; 24] = [
    0x00000000_00000001,
    0x00000000_00008082,
    0x80000000_0000808A,
    0x80000000_80008000,
    0x00000000_0000808B,
    0x00000000_80000001,
    0x80000000_80008081,
    0x80000000_00008009,
    0x00000000_0000008A,
    0x00000000_00000088,
    0x00000000_80008009,
    0x00000000_8000000A,
    0x00000000_8000808B,
    0x80000000_0000008B,
    0x80000000_00008089,
    0x80000000_00008003,
    0x80000000_00008002,
    0x80000000_00000080,
    0x00000000_0000800A,
    0x80000000_8000000A,
    0x80000000_80008081,
    0x80000000_00008080,
    0x00000000_80000001,
    0x80000000_80008008,
];

pub(crate) const SHAKE_128_R_BYTES: usize = (1600 - 256) / 8;
pub(crate) const SHAKE_256_R_BYTES: usize = (1600 - 512) / 8;

/// This is 0b01_1 in keccak bit ordering.
///
/// `01` is the SHA3 domain separation constant, `1` is the multi-rate
/// padding bit.
const SHA_PAD_BYTE: u8 = 0b0000_0110;

/// This is 0b1111_1 in keccak bit ordering.
///
/// `1111` is the SHAKE domain separation constant, `1` is the multi-rate
/// padding bit.
pub(crate) const SHAKE_PAD_BYTE: u8 = 0b0001_1111;

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::test::*;

    /// SHAKE with rate `R` on `message`, ready to read.
    fn shake<const R: usize>(message: &[u8]) -> Shake<R> {
        let mut sponge = Sponge::new();
        sponge.absorb(message);
        Shake::new(&sponge)
    }

    #[test]
    fn shake_incremental_read() {
        // Read SHAKE output in a big chunk, and then incrementally with a variety
        // of chunk sizes.
        //
        // The outputs must agree.
        let mut long = [0u8; 4096];
        shake::<SHAKE_128_R_BYTES>(b"hello").read(&mut long);

        let mut short = [0u8; 511];
        let mut s = shake::<SHAKE_128_R_BYTES>(b"hello");
        let mut i = 0;
        let mut len = 1;
        while (i + len) < long.len() {
            s.read(&mut short[..len]);

            assert_eq!(&long[i..i + len], &short[..len]);
            i += len;
            len = ((len + 1) * 2) % short.len();
        }
    }

    #[test]
    fn one_shot_batch_matches_single() {
        one_shot_batch_matches_single_n::<6>();
        one_shot_batch_matches_single_n::<7>();
    }

    fn one_shot_batch_matches_single_n<const P: usize>() {
        // build the 40-byte inputs in the format `one_shot_batch` requires:
        // SEED || index || SHAKE_PAD_BYTE || zeroes
        let mut inputs = [[0u8; 40]; P];
        for (n, inp) in inputs.iter_mut().enumerate() {
            inp[..32].copy_from_slice(SEED);
            inp[32] = n as u8;
            inp[33] = SHAKE_PAD_BYTE;
        }

        let mut batched = [[0u8; 128]; P];
        shake256_batch(&inputs, &mut batched);

        for (n, inp) in inputs.iter().enumerate() {
            // the absorbed message is the 33 bytes preceding the pad byte
            let mut single = [0u8; 128];
            shake::<SHAKE_256_R_BYTES>(&inp[..33]).read(&mut single);
            assert_eq!(batched[n], single);
        }
    }

    #[test]
    fn squeezing_sponge_4x_shake128_matches_single() {
        // four 40-byte inputs: SEED || i || j || SHAKE_PAD_BYTE || zeroes, with each
        // lane given a distinct message so any lane mix-up would be caught.
        let mut inputs = [[0u8; 40]; 4];
        for (n, inp) in inputs.iter_mut().enumerate() {
            inp[..32].copy_from_slice(SEED);
            inp[32] = n as u8;
            inp[33] = (n as u8) ^ 0x5a;
            inp[34] = SHAKE_PAD_BYTE;
        }

        // batched: three rate-blocks up front, then continue via the returned sponges.
        let mut batched = [[0u8; SHAKE_128_R_BYTES * 3]; 4];
        let sponges = SqueezingSponge4xShake128::new(&[inputs[0], inputs[1], inputs[2], inputs[3]])
            .squeeze(&mut batched);

        const TAIL: usize = SHAKE_128_R_BYTES * 2;
        for (n, (input, mut sponge)) in inputs.iter().zip(sponges).enumerate() {
            // single reference: absorb the 34-byte message, read the same total length.
            let mut single = [0u8; SHAKE_128_R_BYTES * 3 + TAIL];
            shake::<SHAKE_128_R_BYTES>(&input[..34]).read(&mut single);

            // the three eagerly-squeezed blocks must match
            assert_eq!(&batched[n][..], &single[..SHAKE_128_R_BYTES * 3]);

            // and squeezing on must continue the same stream
            let mut tail = [0u8; TAIL];
            sponge.squeeze(&mut tail);
            assert_eq!(&tail[..], &single[SHAKE_128_R_BYTES * 3..]);
        }
    }

    #[cfg(rind_backend = "x86_64")]
    #[test]
    fn shake128_8x_squeeze_matches_single() {
        let _entry = Entry::new_secret();
        let mut inputs = [[0u8; 40]; 8];
        for (n, inp) in inputs.iter_mut().enumerate() {
            inp[..32].copy_from_slice(SEED);
            inp[32] = n as u8;
            inp[33] = (n as u8) ^ 0x5a;
            inp[34] = SHAKE_PAD_BYTE;
        }

        let mut batched = [[0u8; SHAKE_128_R_BYTES * 3]; 8];
        let sponges = shake128_8x_squeeze(&inputs, &mut batched);

        const TAIL: usize = SHAKE_128_R_BYTES * 2;
        for (n, (input, mut sponge)) in inputs.iter().zip(sponges).enumerate() {
            let mut single = [0u8; SHAKE_128_R_BYTES * 3 + TAIL];
            shake::<SHAKE_128_R_BYTES>(&input[..34]).read(&mut single);
            assert_eq!(&batched[n][..], &single[..SHAKE_128_R_BYTES * 3]);

            let mut tail = [0u8; TAIL];
            sponge.squeeze(&mut tail);
            assert_eq!(&tail[..], &single[SHAKE_128_R_BYTES * 3..]);
        }
    }

    #[test]
    fn shake8x_matches_single() {
        let _entry = Entry::new_secret();
        for lanes in 1..=8 {
            let inputs: Vec<[u8; 66]> = (0..lanes)
                .map(|n| core::array::from_fn(|i| (i * 7 + n * 31) as u8))
                .collect();
            let mut x8 = Shake256x8::new(&inputs);
            let mut first = [[0u8; SHAKE_256_R_BYTES * 2]; 8];
            x8.squeeze(&mut first);
            let mut second = [[0u8; SHAKE_256_R_BYTES]; 8];
            x8.squeeze(&mut second);
            for (n, input) in inputs.iter().enumerate() {
                let mut single = [0u8; SHAKE_256_R_BYTES * 3];
                shake::<SHAKE_256_R_BYTES>(input).read(&mut single);
                assert_eq!(
                    first[n][..],
                    single[..SHAKE_256_R_BYTES * 2],
                    "{lanes} lanes"
                );
                assert_eq!(
                    second[n][..],
                    single[SHAKE_256_R_BYTES * 2..],
                    "{lanes} lanes"
                );
            }

            let inputs: Vec<[u8; 34]> = (0..lanes)
                .map(|n| core::array::from_fn(|i| (i * 3 + n * 17) as u8))
                .collect();
            let mut out = [[0u8; SHAKE_128_R_BYTES * 5]; 8];
            Shake128x8::new(&inputs).squeeze(&mut out);
            for (n, input) in inputs.iter().enumerate() {
                let mut single = [0u8; SHAKE_128_R_BYTES * 5];
                shake::<SHAKE_128_R_BYTES>(input).read(&mut single);
                assert_eq!(out[n], single, "{lanes} lanes");
            }
        }
    }

    #[cfg(feature = "slh-dsa")]
    #[test]
    fn shake256_xn_matches_single() {
        let _entry = Entry::new_secret();
        let inputs: [[u8; 300]; 8] =
            core::array::from_fn(|n| core::array::from_fn(|i| (i * 7 + n * 31) as u8));
        for len in [0, 1, 135, 136, 137, 271, 272, 300] {
            for lanes in 1..=8 {
                // Split unevenly, so parts straddle lanes and blocks.
                let inputs: Vec<[&[u8]; 3]> = inputs[..lanes]
                    .iter()
                    .map(|i| [&i[..len / 3], &i[len / 3..len / 2], &i[len / 2..len]])
                    .collect();
                let mut outputs = [[0xA5u8; 40]; 8];
                shake256_xn(&inputs, &mut outputs);
                assert!(outputs[lanes..].iter().all(|o| *o == [0xA5; 40]));
                for (input, output) in inputs.iter().zip(&outputs) {
                    let mut sponge = Shake256Sponge::new();
                    for part in input {
                        sponge.absorb(part);
                    }
                    let mut single = [0u8; 40];
                    Shake::new(&sponge).read(&mut single);
                    assert_eq!(*output, single, "{len} bytes, {lanes} lanes");
                }
            }
        }
    }

    // The one-block path for lanes of at most 32 output bytes, against the
    // one-state sponge, at the part sizes SLH-DSA hashes and at the edges of
    // one block. Three or four lanes go through the registers on a CPU with
    // AVX2; five to eight do only with AVX-512 VL, eight at once, and
    // otherwise take two four-way sponges.
    #[cfg(feature = "slh-dsa")]
    #[test]
    fn shake256_xn_one_block_matches_single() {
        fn check<const OUT: usize>(inputs: &[[u8; 400]; 8]) {
            let _entry = Entry::new_secret();
            for parts in [
                [16, 32, 16],
                [16, 32, 32],
                [24, 32, 48],
                [32, 32, 64],
                [0, 0, 0],
                [1, 1, 1],
                [40, 40, 54],
                [45, 45, 45],
            ] {
                for lanes in 1..=8 {
                    let inputs: Vec<[&[u8]; 3]> = inputs[..lanes]
                        .iter()
                        .map(|i| {
                            let (a, b) = (parts[0], parts[0] + parts[1]);
                            [&i[..a], &i[a..b], &i[b..b + parts[2]]]
                        })
                        .collect();
                    let mut outputs = [[0xa5u8; OUT]; 8];
                    shake256_xn(&inputs, &mut outputs);
                    assert!(
                        outputs[lanes..].iter().all(|o| *o == [0xa5; OUT]),
                        "{parts:?}, {lanes} lanes"
                    );
                    for (input, output) in inputs.iter().zip(&outputs) {
                        let mut sponge = Shake256Sponge::new();
                        for part in input {
                            sponge.absorb(part);
                        }
                        let mut single = [0u8; OUT];
                        Shake::new(&sponge).read(&mut single);
                        assert_eq!(*output, single, "{parts:?}, {lanes} lanes, {OUT} bytes");
                    }
                }
            }
        }
        let inputs: [[u8; 400]; 8] =
            core::array::from_fn(|n| core::array::from_fn(|i| (i * 11 + n * 37 + 5) as u8));
        check::<16>(&inputs);
        check::<24>(&inputs);
        check::<32>(&inputs);
    }

    const SEED: &[u8; 32] = b"Damn right its better than yours";

    #[test]
    fn cavp_shake() {
        #[derive(Debug)]
        enum Kind {
            None,
            Shake128,
            Shake256,
        }

        #[derive(Debug)]
        struct Cavp {
            kind: Kind,
            len: usize,
            message: Vec<u8>,
        }

        impl Default for Cavp {
            fn default() -> Self {
                Self {
                    kind: Kind::None,
                    len: 0,
                    message: Vec::new(),
                }
            }
        }

        impl CavpSink for Cavp {
            fn on_meta(&mut self, meta: &str) {
                match meta {
                    "Input Length = 128" => self.len = 16,
                    "Input Length = 256" => self.len = 32,
                    _ => {}
                }
            }

            fn on_value(&mut self, name: &str, value: Value<'_>) {
                match name {
                    "COUNT" | "Outputlen" => {}
                    "Msg" => self.message = value.bytes(),
                    "Len" => self.len = (value.int() / 8) as usize,
                    "Output" => match self.kind {
                        Kind::None => {}
                        Kind::Shake128 => {
                            let mut buffer = vec![0; value.bytes().len()];
                            shake::<SHAKE_128_R_BYTES>(&self.message[..self.len]).read(&mut buffer);
                            assert_eq!(value.bytes(), buffer);
                        }
                        Kind::Shake256 => {
                            let mut buffer = vec![0; value.bytes().len()];
                            shake::<SHAKE_256_R_BYTES>(&self.message[..self.len]).read(&mut buffer);
                            assert_eq!(value.bytes(), buffer);
                        }
                    },
                    _ => {
                        todo!("{self:?} value {name} = {value:?}");
                    }
                }
            }
        }

        process_cavp(
            "../thirdparty/vectors/cavp/sha3/SHAKE128ShortMsg.rsp",
            &mut Cavp {
                kind: Kind::Shake128,
                ..Cavp::default()
            },
        );
        process_cavp(
            "../thirdparty/vectors/cavp/sha3/SHAKE128LongMsg.rsp",
            &mut Cavp {
                kind: Kind::Shake128,
                ..Cavp::default()
            },
        );
        process_cavp(
            "../thirdparty/vectors/cavp/sha3/SHAKE128VariableOut.rsp",
            &mut Cavp {
                kind: Kind::Shake128,
                ..Cavp::default()
            },
        );

        process_cavp(
            "../thirdparty/vectors/cavp/sha3/SHAKE256ShortMsg.rsp",
            &mut Cavp {
                kind: Kind::Shake256,
                ..Cavp::default()
            },
        );
        process_cavp(
            "../thirdparty/vectors/cavp/sha3/SHAKE256LongMsg.rsp",
            &mut Cavp {
                kind: Kind::Shake256,
                ..Cavp::default()
            },
        );
        process_cavp(
            "../thirdparty/vectors/cavp/sha3/SHAKE256VariableOut.rsp",
            &mut Cavp {
                kind: Kind::Shake256,
                ..Cavp::default()
            },
        );
    }
}
