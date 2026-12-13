// Copyright (c) 2013-2026 Frank Denis
// SPDX-License-Identifier: ISC
//
// Ported from libsodium's NEON Argon2 fill (blamka-round-neon.h and
// argon2-fill-block-neon.c), which ports the Argon2 reference implementation's SSSE3
// rounds, Copyright 2015 Daniel Dinu, Dmitry Khovratovich, Jean-Philippe
// Aumasson, and Samuel Neves, under CC0-1.0.

//! Argon2's compression function G on NEON.
//!
//! The permutation is libsodium's NEON `fill_block`, a port of the Argon2
//! reference implementation's SSSE3 fill, whose lane shuffles it keeps. Five
//! changes, none of which moves a lane:
//!
//! - BlaMka narrows both halves of a pair with one `uzp1`, where the reference
//!   narrows each half alone. The SHA3 build then accumulates the product into
//!   each input with `umlal` and `umlal2`; the plain NEON build doubles a
//!   `umull`, which measured faster on a Cortex-A76 (no SHA3) and slower on an
//!   Apple M1 Pro.
//! - The column rounds read `prev ^ reference` straight from the blocks and the
//!   row rounds XOR and store `next` as they finish, so the 1 KiB state is not
//!   loaded or stored in passes of its own.
//! - With SHA3, `xar` does each round's XOR and rotation in one instruction.
//! - Each pass runs two of its eight rounds at once, step by step. One round
//!   is a single dependency chain two vectors wide: on a Cortex-A76 the
//!   one-round fill spent about two thirds of its cycles stalled in the back
//!   end, and two rounds at once took a third fewer cycles per block.
//! - The plain NEON fill runs rounds 6 and 7 of each pass as scalar code,
//!   one beside each of the first two vector pairs, on the integer units the
//!   vector rounds leave idle. On the A76 that took a further 17% fewer cycles
//!   per block. The SHA3 fill does not: on an Apple M1 Pro the scalar rounds
//!   made the 64 MiB fill about 6% slower.
//!
//! Every operation is an add, 32-by-32-bit multiply, xor, or fixed shuffle on
//! words at fixed positions, so it runs in constant time.

use core::arch::aarch64::*;

use super::cpu::HaveSha3;
use crate::low::generic::argon2::{Argon2Block, Argon2Out};

/// Argon2's compression function, as `low::generic::argon2` defines it, on
/// the fastest code this CPU runs.
#[derive(Clone, Copy)]
pub(crate) enum Argon2Kernel {
    Sha3(HaveSha3),
    Neon,
}

impl Argon2Kernel {
    /// The fastest G this CPU runs, picked once so no block checks again.
    ///
    /// Against the portable G, plain NEON measured 1.06x on a Neoverse-N2,
    /// 1.4x on a Cortex-A76, 1.3x to 1.5x on an Apple M1 Pro, and 0.98x to
    /// 1.03x on a Cortex-A78AE; the SHA3 fill 1.65x to 1.76x on the M1 Pro
    /// but 0.90x to 0.96x on the Neoverse-N2, so only Apple takes it.
    pub(crate) fn new() -> Self {
        match HaveSha3::check_fast() {
            Some(token) => Self::Sha3(token),
            None => Self::Neon,
        }
    }

    /// Writes G(`x`, `y`) to `out`.
    #[inline(always)]
    pub(in crate::low) fn compress(self, x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
        match self {
            // SAFETY: the token proves SHA3, and this backend requires NEON.
            Self::Sha3(_) => unsafe { sha3::compress(x, y, out) },
            // SAFETY: this backend requires NEON.
            Self::Neon => unsafe { neon::compress(x, y, out) },
        }
    }

    /// Fetches `block`'s 16 cache lines toward L1, whatever its kernel.
    #[inline(always)]
    pub(in crate::low) fn prefetch(self, block: *const Argon2Block) {
        prefetch_block(block);
    }
}

/// Fetches `block`'s 16 cache lines toward L1 with `prfm pldl1keep`.
#[inline(always)]
fn prefetch_block(block: *const Argon2Block) {
    for offset in (0..size_of::<Argon2Block>()).step_by(64) {
        // SAFETY: a prefetch never faults and is not architecturally
        // visible, whatever the address.
        unsafe {
            core::arch::asm!(
                "prfm pldl1keep, [{ptr}]",
                ptr = in(reg) block.cast::<u8>().wrapping_add(offset),
                options(readonly, nostack, preserves_flags)
            )
        };
    }
}

/// `x + y + 2 * (x mod 2^32) * (y mod 2^32)` for two pairs of lanes at once,
/// with `umull` and adds. The plain NEON fill's form: on a Cortex-A76 the fill
/// took 4% to 5% longer with [`blamka2_umlal`].
#[target_feature(enable = "neon")]
fn blamka2_umull(
    x0: uint64x2_t,
    x1: uint64x2_t,
    y0: uint64x2_t,
    y1: uint64x2_t,
) -> (uint64x2_t, uint64x2_t) {
    // The low words of `x0` then `x1`, and the same for `y`.
    let x = vuzp1q_u32(vreinterpretq_u32_u64(x0), vreinterpretq_u32_u64(x1));
    let y = vuzp1q_u32(vreinterpretq_u32_u64(y0), vreinterpretq_u32_u64(y1));
    let z0 = vmull_u32(vget_low_u32(x), vget_low_u32(y));
    let z1 = vmull_high_u32(x, y);
    (
        vaddq_u64(vaddq_u64(x0, y0), vaddq_u64(z0, z0)),
        vaddq_u64(vaddq_u64(x1, y1), vaddq_u64(z1, z1)),
    )
}

/// As [`blamka2_umull`], with `umlal`: the SHA3 fill's form. On an Apple M1 Pro
/// it took about 13% less time per block.
#[target_feature(enable = "neon")]
fn blamka2_umlal(
    x0: uint64x2_t,
    x1: uint64x2_t,
    y0: uint64x2_t,
    y1: uint64x2_t,
) -> (uint64x2_t, uint64x2_t) {
    // The low words of `x0` then `x1`, and the same for `y`.
    let x = vuzp1q_u32(vreinterpretq_u32_u64(x0), vreinterpretq_u32_u64(x1));
    let y = vuzp1q_u32(vreinterpretq_u32_u64(y0), vreinterpretq_u32_u64(y1));
    // `(x + xy) + (y + xy)`: one `umlal` into each input and an add, so the
    // product is two instructions deep rather than `umull`, a doubling and two
    // adds. Written in assembly because LLVM folds two `vmlal`s of one product
    // back into `umull` and adds.
    // One block, not four: LLVM's inliner charges each `asm!` as a call, and
    // four of them per BlaMka left the round out of line.
    let (mut a0, mut b0, mut a1, mut b1) = (x0, y0, x1, y1);
    // SAFETY: `umlal` and `umlal2` only read and write the named vector
    // registers; aarch64 requires NEON. Fixed latency, no data-dependent timing.
    unsafe {
        core::arch::asm!(
            "umlal {a0:v}.2d, {x:v}.2s, {y:v}.2s",
            "umlal {b0:v}.2d, {x:v}.2s, {y:v}.2s",
            "umlal2 {a1:v}.2d, {x:v}.4s, {y:v}.4s",
            "umlal2 {b1:v}.2d, {x:v}.4s, {y:v}.4s",
            a0 = inout(vreg) a0 => a0,
            b0 = inout(vreg) b0 => b0,
            a1 = inout(vreg) a1 => a1,
            b1 = inout(vreg) b1 => b1,
            x = in(vreg) x,
            y = in(vreg) y,
            options(pure, nomem, nostack, preserves_flags)
        );
    }
    (vaddq_u64(a0, b0), vaddq_u64(a1, b1))
}

/// `vext` by 8 bytes, the NEON form of the reference's SSSE3 `alignr`.
#[target_feature(enable = "neon")]
fn ext(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
    vreinterpretq_u64_u8(vextq_u8::<8>(
        vreinterpretq_u8_u64(x),
        vreinterpretq_u8_u64(y),
    ))
}

/// The `(B0, B1, C0, C1, D0, D1)` shuffle between a round's halves.
#[target_feature(enable = "neon")]
fn diagonalize(v: &mut [uint64x2_t; 8]) {
    let [_, _, b0, b1, c0, c1, d0, d1] = *v;
    v[2] = ext(b0, b1);
    v[3] = ext(b1, b0);
    v[4] = c1;
    v[5] = c0;
    v[6] = ext(d1, d0);
    v[7] = ext(d0, d1);
}

#[target_feature(enable = "neon")]
fn undiagonalize(v: &mut [uint64x2_t; 8]) {
    let [_, _, b0, b1, c0, c1, d0, d1] = *v;
    v[2] = ext(b1, b0);
    v[3] = ext(b0, b1);
    v[4] = c1;
    v[5] = c0;
    v[6] = ext(d0, d1);
    v[7] = ext(d1, d0);
}

/// Two `BLAKE2_ROUND`s, each on `(A0, A1, B0, B1, C0, C1, D0, D1)`, step by
/// step, with the fill's `g1` and `g2`. A macro, not a function: LLVM would
/// leave a function called from both passes out of line, and pass the 16
/// vectors through the stack.
macro_rules! round {
    ($v:ident) => {
        g1(&mut $v);
        g2(&mut $v);
        diagonalize(&mut $v[0]);
        diagonalize(&mut $v[1]);
        g1(&mut $v);
        g2(&mut $v);
        undiagonalize(&mut $v[0]);
        undiagonalize(&mut $v[1]);
    };
}

/// As `round!`, with a third, scalar round on `$s` (sixteen words, in the
/// lane order the vectors hold) between the vector steps, for the integer
/// units the vector rounds leave idle.
macro_rules! round_with_scalar {
    ($v:ident, $s:ident) => {
        g1(&mut $v);
        super::scalar::half(&mut $s, &super::scalar::COLUMNS, 32, 24);
        g2(&mut $v);
        super::scalar::half(&mut $s, &super::scalar::COLUMNS, 16, 63);
        diagonalize(&mut $v[0]);
        diagonalize(&mut $v[1]);
        g1(&mut $v);
        super::scalar::half(&mut $s, &super::scalar::DIAGONALS, 32, 24);
        g2(&mut $v);
        super::scalar::half(&mut $s, &super::scalar::DIAGONALS, 16, 63);
        undiagonalize(&mut $v[0]);
        undiagonalize(&mut $v[1]);
    };
}

/// The scalar `BLAKE2_ROUND` the fill runs beside two vector rounds.
mod scalar {
    /// The `(a, b, c, d)` words of each G, by column and then by diagonal.
    pub(super) const COLUMNS: [[usize; 4]; 4] =
        [[0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15]];
    pub(super) const DIAGONALS: [[usize; 4]; 4] =
        [[0, 5, 10, 15], [1, 6, 11, 12], [2, 7, 8, 13], [3, 4, 9, 14]];

    /// `x + y + 2 * (x mod 2^32) * (y mod 2^32)`.
    #[inline(always)]
    fn blamka(x: u64, y: u64) -> u64 {
        // Wrapping: the product cannot overflow, but a debug build's
        // overflow check would still branch on the secret operands.
        let product = (x as u32 as u64).wrapping_mul(y as u32 as u64);
        x.wrapping_add(y)
            .wrapping_add(product.wrapping_add(product))
    }

    /// Half of each of four G steps: the rotations by 32 and 24, or by 16
    /// and 63.
    #[inline(always)]
    #[expect(
        clippy::indexing_slicing,
        reason = "gs is COLUMNS or DIAGONALS, whose words are all below 16"
    )]
    pub(super) fn half(s: &mut [u64; 16], gs: &[[usize; 4]; 4], r1: u32, r2: u32) {
        for &[a, b, c, d] in gs {
            s[a] = blamka(s[a], s[b]);
            s[d] = (s[d] ^ s[a]).rotate_right(r1);
            s[c] = blamka(s[c], s[d]);
            s[b] = (s[b] ^ s[c]).rotate_right(r2);
        }
    }
}

/// The fill, built once per instruction set, with or without the scalar
/// rider rounds of `round_with_scalar!`. The caller's module supplies
/// `xor_rotr32`, `xor_rotr24`, `xor_rotr16` and `xor_rotr63`, each
/// `(x ^ y).rotate_right(n)` on both lanes, and `blamka2`.
macro_rules! fill {
    ($features:literal, $scalar_rider:literal) => {
        use core::arch::aarch64::*;
        use core::mem::MaybeUninit;

        use super::{diagonalize, undiagonalize};
        use crate::low::generic::argon2::{Argon2Block, Argon2Out};

        /// Writes G(`prev`, `reference`) to `out`.
        ///
        /// # Safety
        /// The CPU must have every feature this function enables.
        #[target_feature(enable = $features)]
        #[expect(
            clippy::arithmetic_side_effects,
            clippy::indexing_slicing,
            reason = "the vector loops take even col, row <= 6, j < 2, and k < 8, so every lane index is at most 8 * 7 + 7 = 63; the scalar rider runs only for col, row < 4, with k < 16, so every word index is at most 16 * 7 + 15 = 127"
        )]
        pub(super) unsafe fn compress(
            prev: &Argon2Block,
            reference: &Argon2Block,
            out: Argon2Out<'_>,
        ) {
            // Only an `Xor` block is read, and it holds a whole initialized
            // block.
            let (next, with_xor) = match out {
                Argon2Out::Set(out) => (out.as_mut_ptr().cast::<u64>(), false),
                Argon2Out::Xor(out) => (core::ptr::from_mut(out).cast::<u64>(), true),
            };
            let mut state = [MaybeUninit::<uint64x2_t>::uninit(); 64];
            let mut xy = [MaybeUninit::<uint64x2_t>::uninit(); 64];
            // SAFETY: each block is 1024 bytes, sixty-four 16-byte lanes, and
            // every index below is under 64. The column rounds write each
            // `state` and `xy` lane before the row rounds read it, and read
            // `next` only when xoring, before the row rounds overwrite it.
            unsafe {
                // Two independent vector rounds at a time: one round's G
                // steps form a single dependency chain, which a narrow core
                // waits on. With `$scalar_rider`, rounds 6 and 7 of each pass
                // run in scalar registers beside the first two pairs.
                let words = |lanes: *mut MaybeUninit<uint64x2_t>| lanes.cast::<u64>();
                for col in (0..if $scalar_rider { 6 } else { 8 }).step_by(2) {
                    let mut v = [[vdupq_n_u64(0); 8]; 2];
                    for (j, half) in v.iter_mut().enumerate() {
                        for (k, lane) in half.iter_mut().enumerate() {
                            let i = 8 * (col + j) + k;
                            let r = veorq_u64(
                                vld1q_u64(prev.0.as_ptr().add(2 * i)),
                                vld1q_u64(reference.0.as_ptr().add(2 * i)),
                            );
                            xy[i].write(if with_xor {
                                veorq_u64(r, vld1q_u64(next.add(2 * i)))
                            } else {
                                r
                            });
                            *lane = r;
                        }
                    }
                    if $scalar_rider && col < 4 {
                        // Column 6 + col / 2: words 16 * c onwards.
                        let base = 16 * (6 + col / 2);
                        let mut s = [0u64; 16];
                        for (k, word) in s.iter_mut().enumerate() {
                            let r = *prev.0.get_unchecked(base + k)
                                ^ *reference.0.get_unchecked(base + k);
                            words(xy.as_mut_ptr()).add(base + k).write(if with_xor {
                                r ^ next.add(base + k).read()
                            } else {
                                r
                            });
                            *word = r;
                        }
                        round_with_scalar!(v, s);
                        for (k, word) in s.into_iter().enumerate() {
                            words(state.as_mut_ptr()).add(base + k).write(word);
                        }
                    } else {
                        round!(v);
                    }
                    for (j, half) in v.into_iter().enumerate() {
                        for (k, lane) in half.into_iter().enumerate() {
                            state[8 * (col + j) + k].write(lane);
                        }
                    }
                }
                for row in (0..if $scalar_rider { 6 } else { 8 }).step_by(2) {
                    let mut v = [[vdupq_n_u64(0); 8]; 2];
                    for (j, half) in v.iter_mut().enumerate() {
                        for (k, lane) in half.iter_mut().enumerate() {
                            *lane = state[row + j + 8 * k].assume_init();
                        }
                    }
                    if $scalar_rider && row < 4 {
                        // Row 6 + row / 2: lanes r, r + 8, ..., two words each.
                        let r = 6 + row / 2;
                        let mut s = [0u64; 16];
                        for (k, word) in s.iter_mut().enumerate() {
                            *word = words(state.as_mut_ptr())
                                .add(2 * (r + 8 * (k / 2)) + k % 2)
                                .read();
                        }
                        round_with_scalar!(v, s);
                        for (k, word) in s.into_iter().enumerate() {
                            let w = 2 * (r + 8 * (k / 2)) + k % 2;
                            next.add(w)
                                .write(word ^ words(xy.as_mut_ptr()).add(w).read());
                        }
                    } else {
                        round!(v);
                    }
                    for (j, half) in v.into_iter().enumerate() {
                        for (k, lane) in half.into_iter().enumerate() {
                            let i = row + j + 8 * k;
                            let out = veorq_u64(lane, xy[i].assume_init());
                            vst1q_u64(next.add(2 * i), out);
                        }
                    }
                }
            }
        }

        #[target_feature(enable = $features)]
        fn g1(v: &mut [[uint64x2_t; 8]; 2]) {
            let [
                [a0, a1, b0, b1, c0, c1, d0, d1],
                [e0, e1, f0, f1, g0, g1, h0, h1],
            ] = *v;
            let (a0, a1) = blamka2(a0, a1, b0, b1);
            let (e0, e1) = blamka2(e0, e1, f0, f1);
            let d0 = xor_rotr32(d0, a0);
            let h0 = xor_rotr32(h0, e0);
            let d1 = xor_rotr32(d1, a1);
            let h1 = xor_rotr32(h1, e1);
            let (c0, c1) = blamka2(c0, c1, d0, d1);
            let (g0, g1) = blamka2(g0, g1, h0, h1);
            let b0 = xor_rotr24(b0, c0);
            let f0 = xor_rotr24(f0, g0);
            let b1 = xor_rotr24(b1, c1);
            let f1 = xor_rotr24(f1, g1);
            *v = [
                [a0, a1, b0, b1, c0, c1, d0, d1],
                [e0, e1, f0, f1, g0, g1, h0, h1],
            ];
        }

        #[target_feature(enable = $features)]
        fn g2(v: &mut [[uint64x2_t; 8]; 2]) {
            let [
                [a0, a1, b0, b1, c0, c1, d0, d1],
                [e0, e1, f0, f1, g0, g1, h0, h1],
            ] = *v;
            let (a0, a1) = blamka2(a0, a1, b0, b1);
            let (e0, e1) = blamka2(e0, e1, f0, f1);
            let d0 = xor_rotr16(d0, a0);
            let h0 = xor_rotr16(h0, e0);
            let d1 = xor_rotr16(d1, a1);
            let h1 = xor_rotr16(h1, e1);
            let (c0, c1) = blamka2(c0, c1, d0, d1);
            let (g0, g1) = blamka2(g0, g1, h0, h1);
            let b0 = xor_rotr63(b0, c0);
            let f0 = xor_rotr63(f0, g0);
            let b1 = xor_rotr63(b1, c1);
            let f1 = xor_rotr63(f1, g1);
            *v = [
                [a0, a1, b0, b1, c0, c1, d0, d1],
                [e0, e1, f0, f1, g0, g1, h0, h1],
            ];
        }
    };
}

/// Plain NEON: the rotations by 32, 24 and 16 are lane shuffles.
mod neon {
    use super::blamka2_umull as blamka2;

    fill!("neon", true);

    #[target_feature(enable = "neon")]
    fn xor_rotr32(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        vreinterpretq_u64_u32(vrev64q_u32(vreinterpretq_u32_u64(veorq_u64(x, y))))
    }

    #[target_feature(enable = "neon")]
    fn xor_rotr24(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        const TABLE: [u8; 16] = [3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14, 15, 8, 9, 10];
        // SAFETY: `TABLE` is 16 bytes.
        let table = unsafe { vld1q_u8(TABLE.as_ptr()) };
        vreinterpretq_u64_u8(vqtbl1q_u8(vreinterpretq_u8_u64(veorq_u64(x, y)), table))
    }

    #[target_feature(enable = "neon")]
    fn xor_rotr16(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        const TABLE: [u8; 16] = [2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9];
        // SAFETY: `TABLE` is 16 bytes.
        let table = unsafe { vld1q_u8(TABLE.as_ptr()) };
        vreinterpretq_u64_u8(vqtbl1q_u8(vreinterpretq_u8_u64(veorq_u64(x, y)), table))
    }

    #[target_feature(enable = "neon")]
    fn xor_rotr63(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        let z = veorq_u64(x, y);
        veorq_u64(vshrq_n_u64::<63>(z), vaddq_u64(z, z))
    }
}

/// SHA3's `xar`: one instruction for each XOR and rotation.
mod sha3 {
    use super::blamka2_umlal as blamka2;

    fill!("neon,sha3", false);

    #[target_feature(enable = "neon,sha3")]
    fn xor_rotr32(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        vxarq_u64::<32>(x, y)
    }

    #[target_feature(enable = "neon,sha3")]
    fn xor_rotr24(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        vxarq_u64::<24>(x, y)
    }

    #[target_feature(enable = "neon,sha3")]
    fn xor_rotr16(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        vxarq_u64::<16>(x, y)
    }

    #[target_feature(enable = "neon,sha3")]
    fn xor_rotr63(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        vxarq_u64::<63>(x, y)
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::abi::call;
    use crate::low::generic::argon2::assert_matches_portable;

    #[test]
    fn abi() {
        let block = Argon2Block::ZERO;
        call!(prefetch_block, &raw const block);
    }

    #[test]
    fn neon_matches_portable() {
        // SAFETY: this backend requires NEON.
        assert_matches_portable(|x, y, out| unsafe { neon::compress(x, y, out) });
    }

    #[test]
    fn sha3_matches_portable() {
        let Some(_) = HaveSha3::check() else {
            crate::test::skipped("needs HaveSha3");
            return;
        };
        // SAFETY: SHA3 checked above, and this backend requires NEON.
        assert_matches_portable(|x, y, out| unsafe { sha3::compress(x, y, out) });
    }

    // `admin/ct-qemu` traces both fills where the host's valgrind cannot run
    // the binary. The loads and stores cover the whole block, whichever words
    // it holds.
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_argon2() {
        use crate::low::aarch64::ct_qemu;

        let seed = ct_qemu::seed();
        let mut x = Argon2Block::ZERO;
        let mut y = Argon2Block::ZERO;
        let mut next = Argon2Block::ZERO;
        for i in 0..128 {
            x.0[i] = seed.wrapping_mul(i as u64 + 1);
            y.0[i] = seed.rotate_left(17).wrapping_mul(i as u64 + 3);
            next.0[i] = seed.wrapping_add(i as u64);
        }
        let word = ct_qemu::traced(|| {
            // SAFETY: this backend requires NEON.
            unsafe { neon::compress(&x, &y, Argon2Out::Xor(&mut next)) };
            if HaveSha3::check().is_some() {
                // SAFETY: SHA3 checked just above.
                unsafe { sha3::compress(&x, &y, Argon2Out::Xor(&mut next)) };
            }
            next.0[0]
        });
        core::hint::black_box(word);
    }
}
