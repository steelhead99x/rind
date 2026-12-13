// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Argon2id (RFC 9106), version 0x13.
//!
//! Written from RFC 9106 and the structure of its reference implementation
//! (`ref.c`'s `fill_segment` and `index_alpha`), and checked against both's
//! vectors and RustCrypto's `argon2`.

use super::blake2b::{self, Blake2b};
use crate::Error;
use crate::low::{self, Argon2Block as Block, Argon2Kernel, Argon2Memory as Memory};

const VERSION: u32 = 0x13;
// RFC 9106's type `y` for Argon2id.
const ARGON2ID: u32 = 2;
const SYNC_POINTS: usize = 4;
const BLOCK_BYTES: usize = 1024;
const ADDRESSES_PER_BLOCK: usize = 128;
// The most lanes filled in lockstep, each holding its 2 KiB address stream on
// the stack.
const LOCKSTEP: usize = 4;
// How many blocks ahead a lane prefetches its data-independent references.
const PREFETCH_AHEAD: usize = 4;

/// Argon2id's cost, already checked against RFC 9106's limits.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Cost {
    pub(crate) memory_kib: u32,
    pub(crate) passes: u32,
    pub(crate) lanes: u32,
}

/// Fills `out`, 4 through 2^32 - 1 bytes, with Argon2id of `password` and
/// `salt` under the secret key and associated data `secret` and `data`, each
/// under 2^32 bytes.
///
/// Fails with [`Error::OutOfMemory`] if the memory `cost` asks for cannot be
/// allocated.
// Never inlined, so the MXCSR mitigation it holds covers exactly this call
// and everything it calls, as `admin/ct-vartime` counts it.
#[inline(never)]
pub(crate) fn argon2id(
    cost: Cost,
    password: &[u8],
    salt: &[u8],
    secret: &[u8],
    data: &[u8],
    out: &mut [u8],
) -> Result<(), Error> {
    // The AVX2 kernel's `vpmuludq` multiplies password-derived words.
    let _mcdt = low::Mcdt::enter();
    let lanes = cost.lanes as usize;
    let geometry = Geometry::new(cost);
    let mut memory = Memory::new(lanes, geometry.lane_len)?;

    let mut h = Blake2b::new(blake2b::MAX_OUT_LEN);
    for word in [
        cost.lanes,
        out.len() as u32,
        cost.memory_kib,
        cost.passes,
        VERSION,
        ARGON2ID,
        password.len() as u32,
    ] {
        h.update(&word.to_le_bytes());
    }
    h.update(password);
    for input in [salt, secret, data] {
        h.update(&(input.len() as u32).to_le_bytes());
        h.update(input);
    }
    let mut h0 = [0u8; blake2b::MAX_OUT_LEN];
    h.finish(&mut h0);

    // Picked once, so no block checks the CPU again.
    geometry.fill(Argon2Kernel::new(), &mut memory, &h0);

    // The xor of each lane's last block, indexed rather than through
    // `chunks_exact`, whose `len % chunk` the compiler folds away only in
    // some builds, so `admin/ct-vartime` would find it in others.
    let mut last = Block::ZERO;
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "`Cost` holds at least 8 KiB a lane, so lane_len >= 8"
    )]
    for lane in 0..lanes {
        for (last, word) in last
            .0
            .iter_mut()
            .zip(&memory.block(lane, geometry.lane_len - 1).0)
        {
            *last ^= word;
        }
    }
    let mut bytes = [0u8; BLOCK_BYTES];
    for (bytes, word) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(&last.0) {
        *bytes = word.to_le_bytes();
    }
    long_hash(&[&bytes], out);
    Ok(())
}

#[derive(Clone, Copy)]
struct Geometry {
    lanes: u32,
    // 2^64 / lanes rounded up, wrapping to 0 for one lane, for `lane_of`.
    lane_reciprocal: u64,
    passes: u32,
    segment_len: usize,
    lane_len: usize,
}

impl Geometry {
    #[inline]
    fn new(cost: Cost) -> Self {
        // RFC 9106 rounds the memory down to a whole number of segments.
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "`Cost` holds lanes from 1 to 2^24 - 1, so four times lanes fits and is nonzero"
        )]
        let segment_len = cost.memory_kib as usize / (SYNC_POINTS * (cost.lanes as usize));
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "lanes is nonzero, and segment_len * SYNC_POINTS is at most memory_kib, a u32"
        )]
        Self {
            lanes: cost.lanes,
            lane_reciprocal: (u64::MAX / cost.lanes as u64).wrapping_add(1),
            passes: cost.passes,
            segment_len,
            lane_len: segment_len * SYNC_POINTS,
        }
    }

    // Seeds each lane's first two blocks from `h0`, then makes the passes.
    fn fill(&self, g: Argon2Kernel, memory: &mut Memory, h0: &[u8; blake2b::MAX_OUT_LEN]) {
        for lane in 0..self.lanes {
            for column in 0..2u32 {
                memory.push(lane as usize, seed_block(h0, column, lane));
            }
        }
        for pass in 0..self.passes {
            for slice in 0..SYNC_POINTS {
                // A slice's segments reference only each other's earlier slices,
                // so filling them in groups, each group's in lockstep, gives
                // what filling them in parallel would.
                let mut group = 0;
                while group < self.lanes {
                    let end = self.group_end(group);
                    self.fill_segments(g, memory, pass, slice, group, end);
                    group = end;
                }
            }
        }
    }

    // The lane after the lockstep group starting at `group`.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "fill passes group < lanes, so lanes - group is positive, and group + LOCKSTEP < lanes where taken"
    )]
    fn group_end(&self, group: u32) -> u32 {
        match self.lanes - group > LOCKSTEP as u32 {
            true => group + LOCKSTEP as u32,
            false => self.lanes,
        }
    }

    // Fills the segments of lanes `group` up to `end`, at most `LOCKSTEP`
    // of them, a block of each in turn, so a lane's next reference,
    // prefetched once its block is written, loads while the other lanes
    // compress.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "lanes * lane_len is at most memory_kib, a u32; slice < SYNC_POINTS and index < segment_len, so column < lane_len, at least 8; group <= lane < end <= group + LOCKSTEP; and index % ADDRESSES_PER_BLOCK, plus PREFETCH_AHEAD where checked below 128, indexes a block's 128 words"
    )]
    fn fill_segments(
        &self,
        g: Argon2Kernel,
        memory: &mut Memory,
        pass: u32,
        slice: usize,
        group: u32,
        end: u32,
    ) {
        // Argon2id takes its first pass's first half of references from a
        // stream that depends only on public values, and the rest from the
        // memory itself.
        let independent = pass == 0 && slice < SYNC_POINTS / 2;
        // Each lane's address stream: its input and current 128 references.
        // Spelled out, since Aeneas translates no repeat of a constant.
        let mut inputs: [Block; LOCKSTEP] = [Block::ZERO, Block::ZERO, Block::ZERO, Block::ZERO];
        let mut addresses: [Block; LOCKSTEP] = [Block::ZERO, Block::ZERO, Block::ZERO, Block::ZERO];
        // The first two blocks of each lane were set from H0.
        let first = if pass == 0 && slice == 0 { 2 } else { 0 };
        // A branch inside the loop rather than around it, so Aeneas
        // translates the fill below once.
        for lane in group..end {
            if independent {
                let stream = (lane - group) as usize;
                inputs[stream].0[..6].copy_from_slice(&[
                    pass as u64,
                    lane as u64,
                    slice as u64,
                    (self.lanes as usize * self.lane_len) as u64,
                    self.passes as u64,
                    ARGON2ID as u64,
                ]);
                if first != 0 {
                    addresses[stream] = next_addresses(g, &mut inputs[stream]);
                }
            }
        }

        for index in first..self.segment_len {
            let column = slice * self.segment_len + index;
            for lane in group..end {
                let stream = (lane - group) as usize;
                let random = match independent {
                    true => {
                        let word = index % ADDRESSES_PER_BLOCK;
                        if word == 0 {
                            addresses[stream] = next_addresses(g, &mut inputs[stream]);
                        }
                        // The stream is public, so a lane also prefetches a
                        // few of its own blocks ahead, which one lane needs.
                        let ahead = index + PREFETCH_AHEAD;
                        if word + PREFETCH_AHEAD < ADDRESSES_PER_BLOCK && ahead < self.segment_len {
                            let random = addresses[stream].0[word + PREFETCH_AHEAD];
                            memory.prefetch(g, self.reference(pass, slice, lane, ahead, random));
                        }
                        addresses[stream].0[word]
                    }
                    false => self.previous_word(memory, lane, column),
                };

                let (reference_lane, reference_column) =
                    self.reference(pass, slice, lane, index, random);
                memory.compress(
                    g,
                    (lane as usize, column),
                    (reference_lane as usize, reference_column),
                );

                // The block just written picks the lane's next reference,
                // which loads while the group's other lanes compress.
                if !independent && index + 1 < self.segment_len {
                    let random = self.previous_word(memory, lane, column + 1);
                    memory.prefetch(g, self.reference(pass, slice, lane, index + 1, random));
                }
            }
        }
    }

    // The one place Argon2 indexes by a secret: the first word of the block
    // before `column`, the leak that buys its resistance to time-memory
    // trade-offs, which RFC 9106 and RFC 9807 accept, and `AGENTS.md`
    // excepts.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "lane_len >= 8, and column < lane_len"
    )]
    fn previous_word(&self, memory: &Memory, lane: u32, column: usize) -> u64 {
        let previous = match column {
            0 => self.lane_len - 1,
            _ => column - 1,
        };
        low::ct::into_public(memory.block(lane as usize, previous).0[0])
    }

    #[inline]
    fn reference(
        &self,
        pass: u32,
        slice: usize,
        lane: u32,
        index: usize,
        word: u64,
    ) -> (u32, usize) {
        let reference_lane = match pass == 0 && slice == 0 {
            true => lane,
            false => self.lane_of((word >> 32) as u32),
        };
        let reference_column =
            self.reference_index(pass, slice, index, word as u32, reference_lane == lane);
        (reference_lane, reference_column)
    }

    // `word % lanes` by Lemire, Kaser, and Kurz's "Faster remainder by direct
    // computation" (2019), exact for every 32-bit word and lane count. The
    // loop holds no division, so `admin/ct-vartime` finds only the setup's,
    // however the compiler duplicates the loop.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "a u64 times a u32 fits in u128"
    )]
    fn lane_of(&self, word: u32) -> u32 {
        let fraction = self.lane_reciprocal.wrapping_mul(word as u64);
        ((fraction as u128 * self.lanes as u128) >> 64) as u32
    }

    // The reference implementation's `index_alpha`: the column `random`
    // picks, nonuniformly, from the blocks this one may reference.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "slice < SYNC_POINTS and index < segment_len, and the first pass's first slice starts at index 2, so finished is at least 1 and below lane_len; x < 2^32, so finished * x fits in u64 and (finished * x) >> 32 < finished; and start + relative < 2 * lane_len"
    )]
    fn reference_index(
        &self,
        pass: u32,
        slice: usize,
        index: usize,
        random: u32,
        same_lane: bool,
    ) -> usize {
        // The blocks finished before this one, less the one just before it,
        // which it takes anyway, and less, in another lane, the segment
        // being filled alongside this one.
        let finished = match (pass, same_lane) {
            (0, true) => slice * self.segment_len + index - 1,
            (0, false) => slice * self.segment_len - (index == 0) as usize,
            (_, true) => self.lane_len - self.segment_len + index - 1,
            (_, false) => self.lane_len - self.segment_len - (index == 0) as usize,
        } as u64;
        let x = (random as u64 * random as u64) >> 32;
        let relative = finished - 1 - ((finished * x) >> 32);
        let start = match pass {
            0 => 0,
            _ if slice == SYNC_POINTS - 1 => 0,
            _ => (slice + 1) * self.segment_len,
        };
        // Below twice the lane's length, so one subtraction reduces it.
        let column = start + relative as usize;
        match column >= self.lane_len {
            true => column - self.lane_len,
            false => column,
        }
    }
}

// The block H'(H0 || column || lane) that seeds `lane` at `column`.
fn seed_block(h0: &[u8; blake2b::MAX_OUT_LEN], column: u32, lane: u32) -> Block {
    let mut bytes = [0u8; BLOCK_BYTES];
    long_hash(
        &[h0, &column.to_le_bytes(), &lane.to_le_bytes()],
        &mut bytes,
    );
    let mut block = Block::ZERO;
    for (word, bytes) in block.0.iter_mut().zip(bytes.as_chunks::<8>().0) {
        *word = u64::from_le_bytes(*bytes);
    }
    block
}

// The next 128 data-independent references: G(0, G(0, input)), after
// counting `input` up. Word 6 counts the address blocks of one segment, under
// 2^32, so it never wraps; wrapping spares `proofs/Rind/Argon2/Traversal.lean`
// carrying that bound.
fn next_addresses(g: Argon2Kernel, input: &mut Block) -> Block {
    input.0[6] = input.0[6].wrapping_add(1);
    g.g(&Block::ZERO, &g.g(&Block::ZERO, input))
}

// RFC 9106's variable-length hash H', of `out.len()` bytes over the
// concatenation of `input`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "past the early return out.len() > 64, and the loop stops once at most 64 bytes remain, so written + 32 <= out.len()"
)]
fn long_hash(input: &[&[u8]], out: &mut [u8]) {
    let mut h = Blake2b::new(out.len().min(blake2b::MAX_OUT_LEN));
    h.update(&(out.len() as u32).to_le_bytes());
    for input in input {
        h.update(input);
    }
    if out.len() <= blake2b::MAX_OUT_LEN {
        h.finish(out);
        return;
    }

    // Half of each 64-byte hash, each hashing the last, until the last
    // hash's whole length finishes the output.
    let mut v = [0u8; blake2b::MAX_OUT_LEN];
    h.finish(&mut v);
    let mut written = 0;
    loop {
        out[written..written + 32].copy_from_slice(&v[..32]);
        written += 32;
        if out.len() - written <= blake2b::MAX_OUT_LEN {
            break;
        }
        let mut h = Blake2b::new(blake2b::MAX_OUT_LEN);
        h.update(&v);
        h.finish(&mut v);
    }
    let mut h = Blake2b::new(out.len() - written);
    h.update(&v);
    h.finish(&mut out[written..]);
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    fn cost(memory_kib: u32, passes: u32, lanes: u32) -> Cost {
        Cost {
            memory_kib,
            passes,
            lanes,
        }
    }

    #[test]
    fn lane_of_is_remainder() {
        // Every lane count up to RFC 9106's limit is a 24-bit one; the words
        // straddle each multiple and power of two the reduction could slip at.
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        for lanes in (1..=64).chain([255, 256, 257, 1 << 16, (1 << 24) - 1]) {
            let geometry = Geometry::new(cost(8 * lanes, 1, lanes));
            let edges = (0..4u32).flat_map(|k| {
                [
                    k,
                    lanes.wrapping_mul(k).wrapping_sub(1),
                    lanes.wrapping_mul(k),
                    u32::MAX - k,
                ]
            });
            let random = (0..1000).map(|_| {
                state = state
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                (state >> 32) as u32
            });
            for word in edges.chain(random).collect::<Vec<_>>() {
                assert_eq!(geometry.lane_of(word), word % lanes, "{word} % {lanes}");
            }
        }
    }

    #[test]
    fn reference_area_matches_rfc9106() {
        for lanes in 1..=4 {
            for segment_len in 2..=8 {
                let geometry = Geometry::new(cost(4 * segment_len * lanes, 2, lanes));
                let segment_len = segment_len as usize;
                let mut set = vec![2; lanes as usize];
                for pass in 0..2 {
                    for slice in 0..4 {
                        for lane in 0..lanes {
                            let first = if pass == 0 && slice == 0 { 2 } else { 0 };
                            for index in first..segment_len {
                                let column = slice * segment_len + index;
                                let previous = if column == 0 {
                                    4 * segment_len - 1
                                } else {
                                    column - 1
                                };
                                assert!(previous < set[lane as usize] && previous != column);
                                for j2 in 0..lanes {
                                    let reference_lane =
                                        if pass == 0 && slice == 0 { lane } else { j2 };
                                    let mut area = Vec::new();
                                    for age in (1..4).rev() {
                                        if pass != 0 || age <= slice {
                                            let finished = (slice + 4 - age) % 4;
                                            area.extend(
                                                (0..segment_len)
                                                    .map(|i| finished * segment_len + i),
                                            );
                                        }
                                    }
                                    if reference_lane == lane {
                                        area.extend((0..index).map(|i| slice * segment_len + i));
                                        assert_eq!(area.pop(), Some(previous));
                                    } else if index == 0 {
                                        area.pop().unwrap();
                                    }

                                    // Use division in the model and multiply in u128 so the
                                    // test does not rely on the implementation's word widths.
                                    for j1 in [0u32, 1, u32::MAX / 4, u32::MAX / 2, u32::MAX] {
                                        let x = (j1 as u128).pow(2) / 2u128.pow(32);
                                        let distance = area.len() as u128 * x / 2u128.pow(32);
                                        let selected = area[area.len() - 1 - distance as usize];
                                        let word = (j2 as u64) << 32 | j1 as u64;
                                        assert_eq!(
                                            geometry.reference(pass, slice, lane, index, word),
                                            (reference_lane, selected),
                                        );
                                        assert!(selected < set[reference_lane as usize]);
                                        assert_ne!((reference_lane, selected), (lane, column));
                                    }
                                }
                                if pass == 0 {
                                    assert_eq!(set[lane as usize], column);
                                    set[lane as usize] += 1;
                                } else {
                                    assert!(column < set[lane as usize]);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn rfc9106_vector() {
        // RFC 9106, section 5.3.
        let mut tag = [0u8; 32];
        argon2id(
            cost(32, 3, 4),
            &[1; 32],
            &[2; 16],
            &[3; 8],
            &[4; 12],
            &mut tag,
        )
        .unwrap();
        assert_eq!(
            hex::encode(tag),
            "0d640df58d78766c08c037a34a8b53c9d01ef0452d75b65eb52520e96b01e659"
        );
    }

    #[test]
    fn reference_kat() {
        // The reference implementation's `test.c`, for Argon2id version 0x13.
        for (log_memory, passes, lanes, password, salt, tag) in [
            (
                16,
                2,
                1,
                &b"password"[..],
                &b"somesalt"[..],
                "09316115d5cf24ed5a15a31a3ba326e5cf32edc24702987c02b6566f61913cf7",
            ),
            (
                18,
                2,
                1,
                b"password",
                b"somesalt",
                "78fe1ec91fb3aa5657d72e710854e4c3d9b9198c742f9616c2f085bed95b2e8c",
            ),
            (
                8,
                2,
                1,
                b"password",
                b"somesalt",
                "9dfeb910e80bad0311fee20f9c0e2b12c17987b4cac90c2ef54d5b3021c68bfe",
            ),
            (
                8,
                2,
                2,
                b"password",
                b"somesalt",
                "6d093c501fd5999645e0ea3bf620d7b8be7fd2db59c20d9fff9539da2bf57037",
            ),
            (
                16,
                1,
                1,
                b"password",
                b"somesalt",
                "f6a5adc1ba723dddef9b5ac1d464e180fcd9dffc9d1cbf76cca2fed795d9ca98",
            ),
            (
                16,
                4,
                1,
                b"password",
                b"somesalt",
                "9025d48e68ef7395cca9079da4c4ec3affb3c8911fe4f86d1a2520856f63172c",
            ),
            (
                16,
                2,
                1,
                b"differentpassword",
                b"somesalt",
                "0b84d652cf6b0c4beaef0dfe278ba6a80df6696281d7e0d2891b817d8c458fde",
            ),
            (
                16,
                2,
                1,
                b"password",
                b"diffsalt",
                "bdf32b05ccc42eb15d58fd19b1f856b113da1e9a5874fdcc544308565aa8141c",
            ),
        ] {
            let mut out = [0u8; 32];
            argon2id(
                cost(1 << log_memory, passes, lanes),
                password,
                salt,
                &[],
                &[],
                &mut out,
            )
            .unwrap();
            assert_eq!(
                hex::encode(out),
                tag,
                "m=2^{log_memory} t={passes} p={lanes}"
            );
        }
    }

    #[test]
    fn matches_rustcrypto() {
        // Memory that rounds down, lanes that do not divide it, several
        // passes, and tags around H''s 64-byte boundary and longer than a
        // block.
        for (memory_kib, passes, lanes) in
            [(8, 1, 1), (19, 2, 1), (37, 3, 3), (64, 1, 8), (300, 2, 5)]
        {
            for out_len in [4, 63, 64, 65, 96, 97, 1025] {
                let password = b"correct horse battery staple";
                let salt = b"NaCl and pepper";
                let mut ours = vec![0u8; out_len];
                argon2id(
                    cost(memory_kib, passes, lanes),
                    password,
                    salt,
                    b"key",
                    b"data",
                    &mut ours,
                )
                .unwrap();

                let params = argon2::ParamsBuilder::new()
                    .m_cost(memory_kib)
                    .t_cost(passes)
                    .p_cost(lanes)
                    .data(argon2::AssociatedData::new(b"data").unwrap())
                    .output_len(out_len)
                    .build()
                    .unwrap();
                let theirs = argon2::Argon2::new_with_secret(
                    b"key",
                    argon2::Algorithm::Argon2id,
                    argon2::Version::V0x13,
                    params,
                )
                .unwrap();
                let mut expected = vec![0u8; out_len];
                theirs
                    .hash_password_into(password, salt, &mut expected)
                    .unwrap();
                assert_eq!(
                    ours, expected,
                    "m={memory_kib} t={passes} p={lanes} T={out_len}"
                );
            }
        }
    }
}
