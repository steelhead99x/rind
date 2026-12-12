// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Argon2's compression function G (RFC 9106, section 3.5), in portable
//! Rust.
//!
//! Written from RFC 9106. Every operation is an add, multiply, xor, or
//! rotate on 64-bit words at fixed positions, so it runs in constant time
//! wherever 32-by-32-bit multiplication does.

use alloc::vec::Vec;
use core::mem::MaybeUninit;

use crate::Error;
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
use crate::low::Argon2Kernel;
use crate::low::zero_bytes;

/// One 1 KiB block of Argon2's memory, as 128 little-endian words.
#[derive(Clone)]
#[repr(C, align(64))]
pub(crate) struct Argon2Block(pub(crate) [u64; 128]);

impl Argon2Block {
    pub(crate) const ZERO: Self = Self([0; 128]);
}

impl crate::low::Zeroable for Argon2Block {}

/// The block G writes: a fresh one, as the first pass fills, or one it xors
/// into, as later passes do.
pub(in crate::low) enum Argon2Out<'a> {
    Set(&'a mut MaybeUninit<Argon2Block>),
    Xor(&'a mut Argon2Block),
}

impl Argon2Kernel {
    /// G(`x`, `y`).
    pub(crate) fn g(self, x: &Argon2Block, y: &Argon2Block) -> Argon2Block {
        let mut out = MaybeUninit::uninit();
        self.compress(x, y, Argon2Out::Set(&mut out));
        // SAFETY: `Set` writes the whole block.
        unsafe { out.assume_init() }
    }
}

/// Argon2's memory: lanes of blocks, each lane set in order, as the first
/// pass does, so that none needs zeroing before it is written.
///
/// Wipes itself on drop: it is as good as the password to an attacker, who
/// could otherwise finish the hash from it without paying for the memory.
pub(crate) struct Argon2Memory {
    // One reservation per lane, never given a length: `set` says what is
    // initialized. Separate, since one allocation of RFC 9106's first
    // recommendation, 2 GiB, passes `isize::MAX` on 32-bit targets.
    lanes: Vec<Vec<Argon2Block>>,
    lane_len: usize,
    // How many blocks from the start of each lane are set.
    set: Vec<usize>,
}

impl Argon2Memory {
    /// Reserves `lanes` lanes of `lane_len` blocks, none of them set.
    pub(crate) fn new(lanes: usize, lane_len: usize) -> Result<Self, Error> {
        // Built apart from `Self`, so a failed reservation frees the earlier
        // ones without `drop` writing to their untouched pages.
        let mut reserved = Vec::new();
        let mut set = Vec::new();
        reserved
            .try_reserve_exact(lanes)
            .and_then(|()| set.try_reserve_exact(lanes))
            .map_err(|_| Error::OutOfMemory)?;
        for _ in 0..lanes {
            let mut lane = Vec::new();
            lane.try_reserve_exact(lane_len)
                .map_err(|_| Error::OutOfMemory)?;
            reserved.push(lane);
        }
        set.resize(lanes, 0);
        Ok(Self {
            lanes: reserved,
            lane_len,
            set,
        })
    }

    /// Sets `lane`'s next block to `block`.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "Argon2 passes lane < lanes, the length of lanes and set; column < lane_len, asserted, is within the reservation, and column + 1 <= lane_len"
    )]
    pub(crate) fn push(&mut self, lane: usize, block: Argon2Block) {
        let column = self.set[lane];
        assert!(column < self.lane_len);
        self.lanes[lane].spare_capacity_mut()[column].write(block);
        self.set[lane] += 1;
    }

    /// Block `column` of `lane`, which must be set.
    #[expect(
        clippy::indexing_slicing,
        reason = "Argon2 passes lane < lanes, the length of lanes and set"
    )]
    pub(crate) fn block(&self, lane: usize, column: usize) -> &Argon2Block {
        assert!(column < self.set[lane]);
        // SAFETY: the block lies in the lane's reservation, since `set`
        // counts no further than `lane_len`, and is set.
        unsafe { &*self.lanes[lane].as_ptr().add(column) }
    }

    /// Hints that block `column` of `lane` will be read soon. Changes
    /// nothing, so it may name a block not yet set.
    pub(crate) fn prefetch(&self, g: Argon2Kernel, (lane, column): (u32, usize)) {
        if let Some(lane) = self.lanes.get(lane as usize) {
            g.prefetch(lane.as_ptr().wrapping_add(column));
        }
    }

    /// Sets block `column` of `lane` to G of the block before it, wrapping
    /// around the lane, and block `reference`, as `(lane, column)`: setting
    /// it where it is the lane's next unset block, as the first pass does,
    /// and xoring G into it where it is set, as later passes do. Every block
    /// read must be set, and neither the one written.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "lane_len >= 8, as RFC 9106 asks 8 blocks a lane; set and lanes are indexed by lane and reference_lane, which Argon2 keeps below lanes, so lane + 1 fits; head is column blocks and tail follows it, and pick reads i < set <= lane_len, never column; set[lane] < lane_len where it grows"
    )]
    pub(crate) fn compress(
        &mut self,
        g: Argon2Kernel,
        (lane, column): (usize, usize),
        (reference_lane, reference_column): (usize, usize),
    ) {
        let previous = match column {
            0 => self.lane_len - 1,
            _ => column - 1,
        };
        let set = self.set[lane];
        assert!(column < self.lane_len && column <= set && previous < set);
        assert!(reference_column < self.set[reference_lane]);
        assert!(previous != column && (reference_lane, reference_column) != (lane, column));

        let (before, rest) = self.lanes.split_at_mut(lane);
        let (current, after) = rest
            .split_first_mut()
            .expect("set[lane] above indexed lane, so lanes has one from lane on");
        let other = match reference_lane < lane {
            true => Some(&before[reference_lane]),
            false => after.get(reference_lane.wrapping_sub(lane + 1)),
        };
        let (head, rest) = current.spare_capacity_mut().split_at_mut(column);
        let (out_block, tail) = rest
            .split_first_mut()
            .expect("column < lane_len, asserted, and the lane reserved lane_len blocks");
        let pick = |i: usize| match i < column {
            true => &head[i],
            false => &tail[i - column - 1],
        };
        // SAFETY: both are set, as asserted above, and another lane's block
        // lies in its reservation, since its `set` counts no further than
        // `lane_len`.
        let (previous, reference) = unsafe {
            (
                pick(previous).assume_init_ref(),
                match other {
                    Some(other) => &*other.as_ptr().add(reference_column),
                    None => pick(reference_column).assume_init_ref(),
                },
            )
        };
        match column == set {
            true => {
                g.compress(previous, reference, Argon2Out::Set(out_block));
                self.set[lane] += 1;
            }
            // SAFETY: the block is set, since `column` is below `set`.
            false => g.compress(
                previous,
                reference,
                Argon2Out::Xor(unsafe { out_block.assume_init_mut() }),
            ),
        }
    }
}

impl Drop for Argon2Memory {
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "the allocator gave each reservation, so its size in bytes is at most isize::MAX"
    )]
    fn drop(&mut self) {
        for mut lane in self.lanes.drain(..) {
            // SAFETY: the reservation holds `capacity` blocks, any of whose
            // bytes may be overwritten.
            unsafe {
                zero_bytes(
                    lane.as_mut_ptr().cast(),
                    lane.capacity() * size_of::<Argon2Block>(),
                )
            };
        }
        // The lanes' addresses, which differ from call to call, so that
        // `tests/heap_scratch.rs` cannot tell them from bytes of the key.
        // SAFETY: the drained reservation holds `capacity` lanes, any of
        // whose bytes may be overwritten.
        unsafe {
            zero_bytes(
                self.lanes.as_mut_ptr().cast(),
                self.lanes.capacity() * size_of::<Vec<Argon2Block>>(),
            )
        };
    }
}

/// The portable G, where no faster one runs.
#[cfg(not(any(rind_backend = "x86_64", rind_backend = "aarch64")))]
#[derive(Clone, Copy)]
pub(crate) struct Argon2Kernel;

#[cfg(not(any(rind_backend = "x86_64", rind_backend = "aarch64")))]
impl Argon2Kernel {
    /// The fastest G this CPU runs, picked once so no block checks again.
    pub(crate) fn new() -> Self {
        Self
    }

    /// Writes G(`x`, `y`) to `out`.
    #[inline(always)]
    pub(in crate::low) fn compress(self, x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
        argon2_compress(x, y, out)
    }

    /// Prefetches nothing: portable Rust has no hint.
    #[inline(always)]
    pub(in crate::low) fn prefetch(self, _block: *const Argon2Block) {}
}

/// Writes G(`x`, `y`) to `out`.
#[inline(always)]
#[cfg_attr(
    all(rind_backend = "aarch64", not(test)),
    allow(
        dead_code,
        reason = "aarch64 runs NEON instead, and only its tests compare against this"
    )
)]
#[expect(
    clippy::arithmetic_side_effects,
    reason = "row, column < 8 and v < 16, so every word index is below 128"
)]
pub(crate) fn argon2_compress(x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
    let mut r = x.clone();
    for (r, y) in r.0.iter_mut().zip(&y.0) {
        *r ^= y;
    }
    let mut q = r.clone();

    // P over each row of sixteen consecutive words, then over each column of
    // eight pairs of words, a row's length apart.
    for row in 0..8 {
        permute(&mut q, |v| 16 * row + v);
    }
    for column in 0..8 {
        permute(&mut q, |v| 2 * column + (v & 1) + (v / 2) * 16);
    }

    match out {
        // Written word by word rather than moved in whole, which would copy
        // the block once more.
        Argon2Out::Set(out) => {
            let out = out.as_mut_ptr().cast::<u64>();
            for (i, (q, r)) in q.0.iter().zip(&r.0).enumerate() {
                // SAFETY: the block is 128 words, any of which may be written.
                unsafe { out.add(i).write(q ^ r) };
            }
        }
        Argon2Out::Xor(out) => {
            for ((out, q), r) in out.0.iter_mut().zip(&q.0).zip(&r.0) {
                *out ^= q ^ r;
            }
        }
    }
}

// RFC 9106's P, over the sixteen words of `block` that `at` maps 0 through
// 15 to.
#[inline(always)]
#[cfg_attr(
    all(rind_backend = "aarch64", not(test)),
    allow(dead_code, reason = "only argon2_compress calls this")
)]
#[expect(
    clippy::indexing_slicing,
    reason = "argon2_compress passes an at that maps 0..16 below 128 = words.len()"
)]
fn permute(block: &mut Argon2Block, at: impl Fn(usize) -> usize) {
    let words = &mut block.0;
    let mut v = [0u64; 16];
    for (i, v) in v.iter_mut().enumerate() {
        *v = words[at(i)];
    }
    gb(&mut v, 0, 4, 8, 12);
    gb(&mut v, 1, 5, 9, 13);
    gb(&mut v, 2, 6, 10, 14);
    gb(&mut v, 3, 7, 11, 15);
    gb(&mut v, 0, 5, 10, 15);
    gb(&mut v, 1, 6, 11, 12);
    gb(&mut v, 2, 7, 8, 13);
    gb(&mut v, 3, 4, 9, 14);
    for (i, v) in v.iter().enumerate() {
        words[at(i)] = *v;
    }
}

// RFC 9106's GB: BLAKE2b's G with each addition `a + b` replaced by
// `a + b + 2 * lo(a) * lo(b)`, and no message words.
#[inline(always)]
#[cfg_attr(
    all(rind_backend = "aarch64", not(test)),
    allow(dead_code, reason = "only argon2_compress calls this")
)]
#[expect(
    clippy::indexing_slicing,
    reason = "permute passes a, b, c, and d below 16 = v.len()"
)]
fn gb(v: &mut [u64; 16], a: usize, b: usize, c: usize, d: usize) {
    v[a] = fbla(v[a], v[b]);
    v[d] = (v[d] ^ v[a]).rotate_right(32);
    v[c] = fbla(v[c], v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(24);
    v[a] = fbla(v[a], v[b]);
    v[d] = (v[d] ^ v[a]).rotate_right(16);
    v[c] = fbla(v[c], v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(63);
}

#[inline(always)]
#[cfg_attr(
    all(rind_backend = "aarch64", not(test)),
    allow(dead_code, reason = "only argon2_compress calls this")
)]
fn fbla(x: u64, y: u64) -> u64 {
    // Wrapping: a 32x32-bit product cannot overflow, but a debug build's
    // overflow check would still branch on the secret operands.
    let product = (x as u32 as u64).wrapping_mul(y as u32 as u64);
    x.wrapping_add(y).wrapping_add(product.wrapping_mul(2))
}

/// Checks `compress` against the portable G on random blocks, setting and
/// xoring.
#[cfg(all(test, any(rind_backend = "x86_64", rind_backend = "aarch64")))]
pub(in crate::low) fn assert_matches_portable(
    compress: impl Fn(&Argon2Block, &Argon2Block, Argon2Out<'_>),
) {
    let mut seed = 1u64;
    let mut block = || {
        let mut b = Argon2Block::ZERO;
        for w in &mut b.0 {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            *w = seed;
        }
        b
    };
    for _ in 0..16 {
        let (x, y, old) = (block(), block(), block());
        let (mut ours, mut theirs) = (old.clone(), old);
        compress(&x, &y, Argon2Out::Xor(&mut ours));
        argon2_compress(&x, &y, Argon2Out::Xor(&mut theirs));
        assert_eq!(ours.0, theirs.0);

        let (mut ours, mut theirs) = (MaybeUninit::uninit(), MaybeUninit::uninit());
        compress(&x, &y, Argon2Out::Set(&mut ours));
        argon2_compress(&x, &y, Argon2Out::Set(&mut theirs));
        // SAFETY: each `Set` wrote its whole block.
        let (ours, theirs) = unsafe { (ours.assume_init(), theirs.assume_init()) };
        assert_eq!(ours.0, theirs.0);
    }
}
